import Ericksen.PrincipalPhysicalWork
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The spectral factor for differentiation in the outgoing work direction.
Its arguments are the inverse weights of the second metric. -/
def netWorkFactor (t : V) (i j k : Fin 3) := (t j-t k)/(t i-t j)

/-- Differentiation of uᵢⱼ by Zᵣ, for r distinct from the target j. -/
theorem net_work_product_derivative {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) {r j : Fin 3} (ne : r≠j) :
    along (netComponentField X r) (netSimilarityWork L X i j) y =
      netSpeed L X r y * netSpeed L X j y *
      (netD L r (netD L i (L j)) y + netD L i (L j) y * netD L r (L j) y) := by
  have bend : ContDiffAt ℝ ∞ (netD L i (L j)) y := by
    rw [funext (netD_eq L i (L j))];exact (reg i).neg.exp.mul (pd_smooth (reg j) i)
  have diff:=fun k=>(reg k).differentiableAt (by decide)
  have speed : DifferentiableAt ℝ (netSpeed L X j) y := (diff j).exp.mul (differentiableAt_pi.mp rate.1 j)
  unfold netSimilarityWork
  rw [Tilt.along_product _ (bend.differentiableAt (by decide)) speed,net_component_along,net_component_along]
  rw [(net_common_speed_equations diff inj rate r).2.1 j ne]
  ring

/-- The transverse and outgoing work derivatives are fixed by the mixed and
sectional flatness rows. The pole parameter eliminates the other unknown
sectional derivative. The incoming derivative follows from Xu = 0. -/
theorem physical_work_directions {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j k : Fin 3,i≠j → k≠i → k≠j →
      let u:=fun a b=>netSimilarityWork L X a b y
      let D:=fun r=>along (netComponentField X r) (netSimilarityWork L X i j) y
      D k = u k j*u i k ∧ D i = netWorkFactor d i j k*u k i*u k j ∧ D j = -D i-D k := by
  filter_upwards [net.2.2.2,law,physical_net_darboux pos net,physical_similarity_work_invariant inj net law]
    with y h rate flat inv
  intro i j k ij ki kj u D
  let B:=netBends L y
  let T:=fun a b=>netD L a (fun z=>netBends L z b) y
  have bend {a b : Fin 3} (ab : a≠b) : netSlope B a b=netD L a (L b) y := by
    simp [B,netSlope,ab,net_log_offdiag _ _ ab]
  have first (r : Fin 3) {a b : Fin 3} (ab : a≠b) :
      netSlope (T r) a b=netD L r (netD L a (L b)) y := by
    simpa [netSlope,ab,T] using net_log_offdiag_jet h.1 r ab
  have mix:= (flat k j i kj (Ne.symm ki) ij).1
  change netSlope (T k) i j = netSlope B k j*(netSlope B i k-netSlope B i j) at mix
  rw [first k ij,bend kj,bend (Ne.symm ki),bend ij] at mix
  have sec:=(flat i j k ij ki kj).2 (-d j) 1
  change (-d j+1*d i)*(netSlope (T i) i j+(netSlope B i j)^2)+
    (-d j+1*d j)*(netSlope (T j) j i+(netSlope B j i)^2)+
    (-d j+1*d k)*netSlope B k i*netSlope B k j=0 at sec
  rw [first i ij,bend ij,bend ki,bend kj] at sec
  simp only [one_mul,neg_add_cancel,zero_mul,add_zero] at sec
  have slope : netD L i (netD L i (L j)) y+(netD L i (L j) y)^2 =
      netWorkFactor d i j k*netD L k (L i) y*netD L k (L j) y := by
    unfold netWorkFactor
    field_simp [sub_ne_zero.mpr (inj.ne ij)]
    linear_combination sec
  have wi := inv_injective.comp inj
  refine ⟨?_,?_,?_⟩
  · dsimp only [D,u]
    rw [net_work_product_derivative h.1 wi rate i kj,mix]
    unfold netSimilarityWork; ring
  · dsimp only [D,u]
    rw [net_work_product_derivative h.1 wi rate i ij,←pow_two,slope]
    unfold netSimilarityWork;ring
  · have zero:=(inv i j).2
    rw [net_along_speed_sum,net_sum_three_labels ij ki kj] at zero
    dsimp only [D];simp only [net_component_along L]
    linarith only [zero]
end
end Ericksen.OneTwist
