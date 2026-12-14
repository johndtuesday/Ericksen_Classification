import Ericksen.UniformProperSphereMetric
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section
open MeasureTheory

/-- Euclidean length of the image of one tangent vector under a plane map. -/
def sectionSpeed (P : ℝ × ℝ → V) (x v : ℝ × ℝ) : ℝ :=
  Real.sqrt (dot (fderiv ℝ P x v) (fderiv ℝ P x v))

/-- The actual sphere length of a developed C¹ parameter arc on [0,1]. -/
def sectionArcLength (P : ℝ × ℝ → V) (f : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,sectionSpeed P (f t) (deriv f t)

/-- Pullback speed is the Euclidean speed measured on the image curve. -/
theorem section_image_speed {P : ℝ × ℝ → V} {f : ℝ → ℝ × ℝ} (t : ℝ)
    (dp : DifferentiableAt ℝ P (f t)) (df : DifferentiableAt ℝ f t) :
    sectionSpeed P (f t) (deriv f t)=Real.sqrt (dot (deriv (P ∘ f) t) (deriv (P ∘ f) t)) := by
  rw [(dp.hasFDerivAt.comp_hasDerivAt t df.hasDerivAt).deriv];rfl

/-- A comparison of the two squared metrics yields uniform two-sided
speed bounds in the standard product norm on the parameter plane. -/
theorem section_speed_comparison (P : ℝ × ℝ → V) {c C : ℝ} (hc : 0<c)
    (energy : ∀ p h : ℝ × ℝ,let u:=fderiv ℝ P p h
      c*(h.1^2+h.2^2)≤dot u u ∧ dot u u≤C*(h.1^2+h.2^2)) :
    ∃ a b : ℝ,0<a ∧ 0<b ∧ ∀ p h,a*‖h‖≤sectionSpeed P p h ∧ sectionSpeed P p h≤b*‖h‖ := by
  have t:=(energy (0,0) (1,0)).1.trans (energy (0,0) (1,0)).2
  have hC : 0<C:=hc.trans_le (by simpa using t)
  refine ⟨Real.sqrt c,Real.sqrt (2*C),Real.sqrt_pos.mpr hc,Real.sqrt_pos.mpr (by positivity),?_⟩
  intro p h
  have e:=energy p h
  have lower : ‖h‖^2≤h.1^2+h.2^2 := by
    change max |h.1| |h.2| ^2≤_
    rcases le_total |h.1| |h.2| with h'|h'
    · rw [max_eq_right h',sq_abs];linarith [sq_nonneg h.1]
    · rw [max_eq_left h',sq_abs];linarith [sq_nonneg h.2]
  have upper : h.1^2+h.2^2≤2*‖h‖^2 := by
    have u:=pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le h) 2
    have v:=pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le h) 2
    rw [Real.norm_eq_abs,sq_abs] at u v
    linarith
  have absnorm := Real.sqrt_sq (norm_nonneg h)
  constructor
  · rw [← absnorm,← Real.sqrt_mul hc.le]; apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_left lower hc.le).trans e.1
  · rw [← absnorm,← Real.sqrt_mul (by positivity : 0≤2*C)];apply Real.sqrt_le_sqrt
    exact e.2.trans ((mul_le_mul_of_nonneg_left upper hC.le).trans_eq (by ring))

/-- For C¹ data the integrand of the pullback length is continuous. -/
theorem section_arc_speed_continuous {P : ℝ × ℝ → V} {f : ℝ → ℝ × ℝ}
    (reg : ContDiff ℝ 1 P) (curve : ContDiff ℝ 1 f) :
    Continuous (fun t=>sectionSpeed P (f t) (deriv f t)) := by
  have d:=((reg.continuous_fderiv le_rfl).comp curve.continuous).clm_apply (curve.continuous_deriv le_rfl)
  exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _=>
    ((continuous_apply i).comp d).mul ((continuous_apply i).comp d))

/-- Each C¹ piece costs at least the lower speed constant times the
parameter distance between its endpoints. This includes curves with stops. -/
theorem section_arc_distance_lower {P : ℝ × ℝ → V} {f : ℝ → ℝ × ℝ}
    (reg : ContDiff ℝ 1 P) (curve : ContDiff ℝ 1 f) {a : ℝ} (ha : 0≤a)
    (lower : ∀ x v,a*‖v‖≤sectionSpeed P x v) : a*dist (f 0) (f 1)≤sectionArcLength P f := by
  have ct:=curve.continuous_deriv le_rfl
  have ft:=intervalIntegral.integral_deriv_eq_sub (a:=0) (b:=1)
    (fun t _=>curve.differentiable le_rfl t) (ct.intervalIntegrable ..)
  have d:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=deriv f) (zero_le_one : (0:ℝ)≤1)
  rw [ft,← dist_eq_norm,dist_comm] at d
  calc
    _ ≤ a*(∫ t in (0:ℝ)..1, ‖deriv f t‖) := mul_le_mul_of_nonneg_left d ha
    _ = ∫ t in (0:ℝ)..1,a*‖deriv f t‖ := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul ct.norm).intervalIntegrable ..)
      ((section_arc_speed_continuous reg curve).intervalIntegrable ..) (fun t _=>lower _ _)

/-- The straight parameter segment provides a path whose image length is
at most the upper speed constant times the distance between its endpoints. -/
theorem section_straight_arc {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {b : ℝ}
    (upper : ∀ x v,sectionSpeed P x v≤b*‖v‖) (x y : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ,ContDiff ℝ 1 f ∧ f 0=x ∧ f 1=y ∧ sectionArcLength P f≤b*dist x y := by
  let f:=fun t : ℝ=>x+t • (y-x)
  have cf : ContDiff ℝ 1 f:=contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨f,cf,by simp [f],by simp [f],?_⟩
  have de (t : ℝ) : deriv f t=y-x := by
    simpa only [one_smul] using (((hasDerivAt_id t).smul_const (y-x)).const_add x).deriv
  have h:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun t=>sectionSpeed P (f t) (deriv f t))
    (g:=fun _=>b*‖y-x‖) zero_le_one ((section_arc_speed_continuous reg cf).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun t _=>by dsimp only;rw [de];apply upper)
  simpa [sectionArcLength,dist_comm x y,dist_eq_norm] using h
end
end Ericksen.OneTwist
