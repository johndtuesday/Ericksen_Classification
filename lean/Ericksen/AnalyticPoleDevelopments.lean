import Ericksen.AnalyticPoleCoframe
import Ericksen.AnalyticNetDevelopments
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- An actual analytic flat pole development with lapse as first coordinate.
The map and its specified local inverse are analytic at corresponding marks.
The displayed pullback identity retains the constant binary metric. -/
def netAnalyticPoleCoordinates (L : Fin 3→V→ℝ) (t : V) (n i j : Fin 3) (z : V) : Prop :=
  ∃ K : Chart,∃ A B C : ℝ,K.base.coords=0 ∧ AnalyticAt ℝ (placed K) 0 ∧
    AnalyticAt ℝ (inverseCoord K) (placed K 0) ∧ A*C-B^2≠0 ∧
    (∀ x,placed K x 0=netLapse L n (netSliceMap z i j x) ∧ placed K x 2=x 2) ∧
    ∀ᶠ x in 𝓝 (0:V),∀ v : V,
      let y:=netSliceMap z i j x
      let u:=fderiv ℝ (placed K) x v
      (netLapse L i y*v 0)^2/t i+(netLapse L j y*v 1)^2/t j=
        A*(u 0)^2+2*B*u 0*u 1+C*(u 1)^2

/-- Every smooth pole chart supplied by the affine lapse construction has
analytic coordinates at its mark when the log lengths are analytic there.
The proof uses the constant pullback form, including at a nonzero null lapse. -/
theorem analytic_of_affine_pole_coordinates {L : Fin 3→V→ℝ} {t z : V} {n i j : Fin 3}
    (al : ∀ k,AnalyticAt ℝ (L k) z) (leaf : netAffineLeafDevelopment L t n i j z) :
    netAnalyticPoleCoordinates L t n i j z := by
  obtain ⟨K,A,B,C,mark,nd,axes,met⟩ := leaf
  have mem : (0:V)∈K.source := mark ▸ K.hasBase
  let Y := netSliceMap z i j
  have zero : Y 0=z := by simp [Y,netSliceMap]
  have ay : AnalyticAt ℝ Y 0 := analyticAt_const.add ((netSliceLinear i j).analyticAt 0)
  have lens (k : Fin 3) : AnalyticAt ℝ (fun x=>netLapse L k (Y x)) 0 :=
    (show AnalyticAt ℝ (fun u=>Real.exp (L k u)) (Y 0) by rw [zero]; exact (al k).rexp').comp ay
  let weight (k : Fin 3) (x : V) := (netLapse L k (Y x))^2*(t k)⁻¹
  have aw (k) : AnalyticAt ℝ (weight k) 0 := ((lens k).pow 2).mul analyticAt_const
  have an := analytic_pole_coframe K mem A B C nd (aw i) (aw j)
    ((lens n).congr (.of_forall fun x=>(axes x).1.symm))
    (((ContinuousLinearMap.proj 2 : V→L[ℝ] ℝ).analyticAt 0).congr (.of_forall fun x=>(axes x).2.symm)) (by
      filter_upwards [met] with x hx
      intro v
      dsimp only
      rw [← hx v]
      simp only [weight,Y,div_eq_mul_inv,mul_pow]; ring)
  exact ⟨K,A,B,C,mark,an,chart_image_analytic K (singleton_subset_iff.mpr mem)
    (fun x h=>(mem_singleton_iff.mp h) ▸ an) _ ⟨0,mem_singleton _,rfl⟩,nd,axes,met⟩

/-- At every nearby mark of an ordered physical net, each simple pole
with a nonzero indicated incoming bend admits an analytic lapse coordinate
system of the leaf, together with its analytic inverse. -/
theorem physical_analytic_pole_charts {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3→V→ℝ}
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    ∀ᶠ z in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ b : ℝ,b≠0 →
      netD L i (L n) z≠0 → netAnalyticPoleCoordinates L (fun m=> -b*d n+b*d m) n i j z := by
  filter_upwards [physical_net_chart_analytic pos inj net ord,physical_affine_pole_leaf pos inj net] with z reg leaf
  exact fun n i j ij ni nj b hb live=>analytic_of_affine_pole_coordinates reg.1 (leaf n i j ij ni nj b hb live)
end
end Ericksen.OneTwist
