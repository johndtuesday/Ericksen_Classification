import Ericksen.KillingSectionGram
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Local
noncomputable section

/-- Speed in the normalized section metric at a parameter point. -/
def killingPlaneSpeed (s : ℝ × ℝ → V) (p v : ℝ × ℝ) := Real.sqrt (killingSectionGram (s p) v v)

/-- The actual normalized length of a parameter arc on the unit interval. -/
def killingArcLength (s : ℝ × ℝ → V) (f : ℝ → ℝ × ℝ) :=
  ∫ t in (0:ℝ)..1,killingPlaneSpeed s (f t) (deriv f t)

/-- Continuity of the squared-speed formula along a C¹ arc, including stops. -/
theorem killing_arc_speed_continuous (s : ℝ × ℝ → V) (reg : Continuous s)
    {f : ℝ → ℝ × ℝ} (curve : ContDiff ℝ 1 f) :
    Continuous (fun t=>killingPlaneSpeed s (f t) (deriv f t)) := by
  have coord (i : Fin 3) := (continuous_apply i).comp (reg.comp curve.continuous)
  have v:=curve.continuous_deriv le_rfl
  unfold killingPlaneSpeed killingSectionGram
  exact Real.continuous_sqrt.comp (((((coord 0).mul v.fst).mul v.fst).add (((coord 1).mul v.snd).mul v.snd)).sub
    ((((coord 0).mul v.fst).add ((coord 1).mul v.snd)).mul (((coord 0).mul v.fst).add ((coord 1).mul v.snd))))

/-- The standard product norm and the actual horizontal speed are comparable
with constants δ and √2 at every parameter point. -/
theorem killing_speed_comparison (s : ℝ × ℝ → V) {δ : ℝ} (hd : 0<δ)
    (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1) (p v : ℝ × ℝ) :
    δ*‖v‖≤killingPlaneSpeed s p v ∧ killingPlaneSpeed s p v≤Real.sqrt 2*‖v‖ := by
  have e:=killing_section_bounds (s p) hd.le (share p) (sum p) v
  have lower : ‖v‖^2≤v.1^2+v.2^2 := by
    change max |v.1| |v.2| ^2≤_
    rcases le_total |v.1| |v.2| with h|h
    · rw [max_eq_right h,sq_abs];linarith [sq_nonneg v.1]
    · rw [max_eq_left h,sq_abs];linarith [sq_nonneg v.2]
  have upper : v.1^2+v.2^2≤2*‖v‖^2 := by
    have u:=pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
    have w:=pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
    rw [Real.norm_eq_abs,sq_abs] at u w
    linarith
  constructor
  · have h:=Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left lower (sq_nonneg δ)).trans e.1)
    simpa only [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd.le,Real.sqrt_sq (norm_nonneg v)] using h
  · have h:=Real.sqrt_le_sqrt (e.2.trans upper)
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (norm_nonneg v)] using h

/-- Each C¹ piece costs at least the lower speed constant times the
parameter distance between its endpoints. This includes curves with stops. -/
theorem killing_arc_distance_lower {P : ℝ × ℝ → V} {f : ℝ → ℝ × ℝ}
    (reg : Continuous P) (curve : ContDiff ℝ 1 f) {a : ℝ} (ha : 0≤a)
    (lower : ∀ x v,a*‖v‖≤killingPlaneSpeed P x v) : a*dist (f 0) (f 1)≤killingArcLength P f := by
  have ct:=curve.continuous_deriv le_rfl
  have ft:=intervalIntegral.integral_deriv_eq_sub (a:=0) (b:=1)
    (fun t _=>curve.differentiable le_rfl t) (ct.intervalIntegrable ..)
  have d:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=deriv f) (zero_le_one : (0:ℝ)≤1)
  rw [ft,← dist_eq_norm,dist_comm] at d
  calc
    _ ≤ a*(∫ t in (0:ℝ)..1, ‖deriv f t‖) := mul_le_mul_of_nonneg_left d ha
    _ = ∫ t in (0:ℝ)..1,a*‖deriv f t‖ := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul ct.norm).intervalIntegrable ..)
      ((killing_arc_speed_continuous _ reg curve).intervalIntegrable ..) (fun t _=>lower _ _)

/-- The straight parameter segment provides a path whose image length is
at most the upper speed constant times the distance between its endpoints. -/
theorem killing_straight_arc {P : ℝ × ℝ → V} (reg : Continuous P) {b : ℝ}
    (upper : ∀ x v,killingPlaneSpeed P x v≤b*‖v‖) (x y : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ,ContDiff ℝ 1 f ∧ f 0=x ∧ f 1=y ∧ killingArcLength P f≤b*dist x y := by
  let f:=fun t : ℝ=>x+t • (y-x)
  have cf : ContDiff ℝ 1 f:=contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨f,cf,by simp [f],by simp [f],?_⟩
  have de (t : ℝ) : deriv f t=y-x := by
    simpa only [one_smul] using (((hasDerivAt_id t).smul_const (y-x)).const_add x).deriv
  have h:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun t=>killingPlaneSpeed P (f t) (deriv f t))
    (g:=fun _=>b*‖y-x‖) zero_le_one ((killing_arc_speed_continuous _ reg cf).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun t _=>by dsimp only;rw [de];apply upper)
  simpa [killingArcLength,dist_comm x y,dist_eq_norm] using h
end
end Ericksen.OneTwist
