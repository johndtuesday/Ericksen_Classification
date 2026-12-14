import Ericksen.WeakMeridianTests

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- Linear embedding of a signed meridian into transverse and axial Cartesian coordinates. -/
def meridianRay (n : X) : P →L[ℝ] Space :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2=>ℝ) 0).smulRight n).prod
    (ContinuousLinearMap.proj 1)

/-- The Euclidean transverse radius is homogeneous of degree one. -/
theorem radius_meridian_smul (r : ℝ) (n : X) : radius (r • n)=|r| *radius n := by
  simp [radius,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,Real.sqrt_sq_eq_abs,Real.sqrt_mul (sq_nonneg r)]

/-- Restrict a Cartesian test to a single positive ray and extend by zero on the other side. -/
def positiveRayTest (n : X) (t : Space→ℝ) (y : P) : ℝ :=
  if 0<y 0 then t (meridianRay n y) else 0

/-- A tube exclusion becomes the same uniform cutoff on every unit ray. -/
theorem positiveRayTest_cut {n : X} (unit : radius n=1) {t : Space→ℝ} {ε : ℝ}
    (cut : ∀ p : Space,radius p.1≤ε → t p=0) {y : P} (h : y 0≤ε) :
    positiveRayTest n t y=0 := by
  unfold positiveRayTest
  split_ifs with pos
  · apply cut
    change radius (y 0 • n)≤ε
    simpa [radius_meridian_smul,unit,abs_of_pos pos] using h
  · rfl

/-- The positive-ray extension is C¹ across zero because it vanishes on an open strip. -/
theorem positiveRayTest_regular {n : X} (unit : radius n=1) {t : Space→ℝ}
    (ct : ContDiff ℝ 1 t) {ε : ℝ} (ep : 0<ε) (cut : ∀ p : Space,radius p.1≤ε → t p=0) :
    ContDiff ℝ 1 (positiveRayTest n t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases pos : 0<y 0
  · apply ((ct.comp (meridianRay n).contDiff).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const (continuous_apply (0:Fin 2))).mem_nhds pos] with q hq
    simp [positiveRayTest,hq]
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_apply (0:Fin 2)) continuous_const).mem_nhds
      (lt_of_le_of_lt (not_lt.mp pos) ep)] with q hq
    exact positiveRayTest_cut unit cut hq.le

/-- Projecting the Cartesian support to radius and height bounds the support of every ray test. -/
theorem positiveRayTest_compact {n : X} (unit : radius n=1) {t : Space→ℝ} (hc : HasCompactSupport t) :
    HasCompactSupport (positiveRayTest n t) := by
  let f (p : Space) : P := ![radius p.1,p.2]
  have cf : Continuous f := by apply continuous_pi;intro i;fin_cases i <;> simp [f,radius] <;> fun_prop
  apply (hc.image cf).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hc.image cf).isClosed
  intro y hy
  by_cases pos : 0<y 0
  · refine ⟨meridianRay n y,subset_closure ?_,?_⟩
    · simpa [Function.mem_support,positiveRayTest,pos] using hy
    · have rad : radius (y 0 • n)=y 0 := by simp [radius_meridian_smul,unit,abs_of_pos pos]
      funext i
      fin_cases i <;> simp [f,meridianRay,rad]
  · simp [Function.mem_support,positiveRayTest,pos] at hy

/-- At positive radius the Cartesian pairing on a ray is the quotient flux applied
to the two actual partial derivatives of the restricted test. -/
theorem meridian_test_pairing {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {n : X} (unit : radius n=1)
    {t : Space→ℝ} (ct : ContDiff ℝ 1 t) {y : P} (pos : 0<y 0) (dp : DifferentiableAt ℝ ψ y) :
    pairing (constitutiveField A ψ (meridianRay n y)) (cartesianGradient t (meridianRay n y)) =
      ∑ i,quotientFlux A ψ i y*fderiv ℝ (positiveRayTest n t) y (basisVector i) := by
  have rad : radius (y 0 • n)=y 0 := by simp [radius_meridian_smul,unit,abs_of_pos pos]
  have yy : (![radius (y 0 • n),y 1]:P)=y := by ext i;fin_cases i <;> simp [rad]
  have direct (i : Fin 4) : direction (y 0 • n) i=n i := by simp [direction,rad,Pi.smul_apply,smul_eq_mul,pos.ne',mul_div_cancel_left₀]
  have ff : constitutiveField A ψ (meridianRay n y) =
      quotientFlux A ψ 0 y • meridianRay n (basisVector 0) +
      quotientFlux A ψ 1 y • meridianRay n (basisVector 1) := by
    change coefficientAction (A ![radius (y 0 • n),y 1]) (direction (y 0 • n)) (cartesianGradient (scalarLift ψ) (y 0 • n,y 1))=_
    rw [constitutive_flux A ψ (y 0 • n) (y 1) (rad.symm ▸ pos) (yy.symm ▸ dp)]
    ext i <;> simp [flux,yy,direct,meridianRay,basisVector,mul_comm]
  have eq : positiveRayTest n t =ᶠ[𝓝 y] t ∘ meridianRay n := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply (0:Fin 2))).mem_nhds pos] with q hq
    simp [positiveRayTest,hq]
  rw [pairing_gradient_eq_fderiv ((ct.differentiable le_rfl).differentiableAt),ff,eq.fderiv_eq,
    fderiv_comp y (ct.differentiable le_rfl _) (meridianRay n).differentiableAt,Fin.sum_univ_two]
  simp

end
end Ericksen.Variable

