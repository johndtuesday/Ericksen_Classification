import Ericksen.MiddlePolePrimitive
import Ericksen.AnalyticPoleDevelopments
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Coordinate differential of (middle time, lapse, companion). Its
determinant is minus the two spatial rows' determinant, regardless of their
time derivatives. -/
theorem moving_null_chart_jacobian {l Z : V → ℝ} {p : V} (hl : AnalyticAt ℝ l p) (hz : AnalyticAt ℝ Z p) :
    let D := fun y : V => (![y 1,l y,Z y] : V)
    AnalyticAt ℝ D p ∧ (jac D p).det= -(pd 0 l p*pd 2 Z p-pd 2 l p*pd 0 Z p) ∧
      ∀ v, fderiv ℝ D p v= ![v 1,fderiv ℝ l p v,fderiv ℝ Z p v] := by
  intro D
  have a : AnalyticAt ℝ D p := by
    apply analyticAt_pi_iff.mpr; intro i;fin_cases i
    exact (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).analyticAt p
    exact hl
    exact hz
  let J := ContinuousLinearMap.pi (![ContinuousLinearMap.proj 1,fderiv ℝ l p,fderiv ℝ Z p] : Fin 3 → V →L[ℝ] ℝ)
  have d : HasFDerivAt D J p := by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    exact (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).hasFDerivAt
    exact hl.differentiableAt.hasFDerivAt
    exact hz.differentiableAt.hasFDerivAt
  have e (v) : fderiv ℝ D p v= ![v 1,fderiv ℝ l p v,fderiv ℝ Z p v] := by
    rw [d.fderiv];funext i;fin_cases i <;> rfl
  refine ⟨a,?_,e⟩
  simp [Matrix.det_fin_three,jac,e,basisVector,pd];ring

/-- Oriented spatial Jacobian of the lapse and height coordinates on a
middle-pole leaf, with its original two principal labels held in order. -/
def nullSpatialJac (l Z : V → ℝ) (y : V) :=
  pd 0 l y*pd 2 Z y-pd 2 l y*pd 0 Z y

/-- A single analytic chart on the full physical parameter neighborhood has
coordinates (middle time, positive lapse, height). Its inverse is analytic
at the image mark and its tangential metric is exactly twice dx dz. -/
def isMovingMiddlePoleChart (L : Fin 3 → V → ℝ) (t p : V) (Z : V → ℝ) (K : PartialHomeomorph V V) : Prop :=
    (K : V → V)=(fun y=>![y 1,netLapse L 1 y,Z y]) ∧
    p∈K.source ∧ AnalyticAt ℝ (K : V → V) p ∧ AnalyticAt ℝ K.symm (K p) ∧
    (∃ c : ℝ,c≠0 ∧ ∀ᶠ y in 𝓝 p,c*nullSpatialJac (netLapse L 1) Z y=netLapse L 0 y*netLapse L 2 y) ∧
    ∀ᶠ y in 𝓝 p,∀ v : V,v 1=0 →
      (netLapse L 0 y*v 0)^2/t 0+(netLapse L 2 y*v 2)^2/t 2=
      2*(fderiv ℝ (K : V → V) y v 1)*(fderiv ℝ (K : V → V) y v 2)

/-- Existence of a parameter-dependent analytic flat development with
the actual physical lapse as coordinate and signed area normalization. -/
def movingMiddlePoleChart (L : Fin 3 → V → ℝ) (t p : V) : Prop :=
  ∃ (Z : V → ℝ) (K : PartialHomeomorph V V),isMovingMiddlePoleChart L t p Z K

/-- The null companion pairs with the actual lapse on every nearby time
slice. Jointly analytic log lengths, parallel lapse, vanishing lapse norm
as a germ, and a live transverse reading at the mark suffice for the chart. -/
theorem moving_middle_null_chart {L : Fin 3 → V → ℝ} {t p : V}
    (reg : ∀ i,AnalyticAt ℝ (L i) p) (nz : ∀ i,i≠1 → t i≠0)
    (parallel : ∀ᶠ y in 𝓝 p,netPoleHessianZero L t 1 0 2 y)
    (null : ∀ᶠ y in 𝓝 p,netLapseNorm L t 1 0 2 y=0)
    (live : netLapseForm L 1 0 p≠0) : movingMiddlePoleChart L t p := by
  obtain ⟨s,hs,weight,pair⟩ := net_null_direction (nz 0 (by decide)) live null.self_of_nhds
  let c := -t 2*s
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr (nz 2 (by decide))) hs
  let N := netNullPairing L t 1 0 2 s
  let A := fun y => c*(netLapse L 0 y*(N y)⁻¹)
  let B := fun y => t 0*(netLapse L 2 y*(N y)⁻¹)
  have aL (i) : AnalyticAt ℝ (netLapse L i) p := (reg i).rexp'
  have af (i) : AnalyticAt ℝ (netLapseForm L 1 i) p := by
    rw [show netLapseForm L 1 i = _ from funext (netD_eq L i (netLapse L 1))]
    exact (reg i).neg.rexp'.mul (null_partial_analytic (aL 1) i)
  have an : AnalyticAt ℝ N p := (analyticAt_const.mul (af 0)).add (analyticAt_const.mul (af 2))
  have hn : N p≠0 := pair
  have nonzero := an.continuousAt.eventually_ne hn
  have aA : AnalyticAt ℝ A p := analyticAt_const.mul ((aL 0).mul (an.inv hn))
  have aB : AnalyticAt ℝ B p := analyticAt_const.mul ((aL 2).mul (an.inv hn))
  have regNear := eventually_all.mpr fun i => (reg i).eventually_analyticAt
  obtain ⟨ψ,aψ,d₀,d₂⟩ := middle_pole_pair_primitive aA aB (by
    filter_upwards [regNear,parallel,nonzero] with y ar h ne
    exact (net_null_companion_closed (i:=0) (j:=2) (n:=1) (by decide) (by decide) (by decide)
      nz hs weight (fun i => (ar i).contDiffAt) h ne).symm)
  let Z := fun y => ψ y/c
  have aZ : AnalyticAt ℝ Z p := aψ.div analyticAt_const hc
  let D := fun y : V => (![y 1,netLapse L 1 y,Z y] : V)
  have derivatives (i) (y) (ay : AnalyticAt ℝ ψ y) : pd i Z y=pd i ψ y/c := by
    simpa [Z,pd,div_eq_mul_inv,mul_comm] using DFunLike.congr_fun (ay.differentiableAt.hasFDerivAt.mul_const c⁻¹).fderiv (basisVector i)
  have area : ∀ᶠ y in 𝓝 p,c*nullSpatialJac (netLapse L 1) Z y=netLapse L 0 y*netLapse L 2 y := by
    filter_upwards [aψ.eventually_analyticAt,d₀,d₂,nonzero] with y ay u v ne
    unfold nullSpatialJac
    rw [derivatives 0 y ay,derivatives 2 y ay,u,v,net_pd_from_frame L 0,net_pd_from_frame L 2]
    change c*(netLapse L 0 y*netLapseForm L 1 0 y*(B y/c)-netLapse L 2 y*netLapseForm L 1 2 y*(A y/c))=_
    dsimp only [A,B];field_simp [ne,hc]; dsimp only [N,netNullPairing,c];ring
  have det : (jac D p).det≠0 := by
    rw [(moving_null_chart_jacobian (aL 1) aZ).2.1,neg_ne_zero]
    intro hz
    have eq := area.self_of_nhds
    change nullSpatialJac (netLapse L 1) Z p=0 at hz
    rw [hz,mul_zero] at eq
    exact (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) eq.symm
  have aD := (moving_null_chart_jacobian (aL 1) aZ).1
  obtain ⟨K,placed,src,back⟩ := null_analytic_coordinate_inverse aD det
  refine ⟨Z,K,placed,src,placed ▸ aD,placed ▸ back,⟨c,hc,area⟩,?_⟩
  rw [placed]
  filter_upwards [(aL 1).eventually_analyticAt,aZ.eventually_analyticAt,aψ.eventually_analyticAt,
    d₀,d₂,nonzero,null] with y al az ap u v ne zero
  intro h ht
  have lin (g : V → ℝ) : fderiv ℝ g y h=h 0*pd 0 g y+h 2*pd 2 g y := by
    have e : h=h 0 • basisVector 0+h 2 • basisVector 2 := by funext i;fin_cases i <;> simp [basisVector,ht]
    conv_lhs => rw [e,map_add,map_smul,map_smul]
    rfl
  rw [(moving_null_chart_jacobian al az).2.2 h]
  change _=2*fderiv ℝ (netLapse L 1) y h*fderiv ℝ Z y h
  rw [lin,lin,derivatives 0 y ap,derivatives 2 y ap,u,v,net_pd_from_frame L 0,net_pd_from_frame L 2]
  have e := net_null_pair_metric (nz 0 (by decide)) (nz 2 (by decide)) hs weight ne
    (netLapse L 0 y*h 0) (netLapse L 2 y*h 2)
  change t 0*(netLapseForm L 1 0 y)^2+t 2*(netLapseForm L 1 2 y)^2=0 at zero
  dsimp only at e; rw [zero,zero_div,zero_mul,sub_zero] at e
  calc
    _ = _ := e
    _ = _ := by dsimp only [A,B,N,netNullPairing,c,netLapseForm];ring

end
end Ericksen.OneTwist
