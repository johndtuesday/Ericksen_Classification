import Ericksen.WeakBallPoincare

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
noncomputable section

/-- If at every point one of two observables reaches a level, a common
variance bound prevents both centers from lying far below it. -/
theorem paired_center_alternative {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (pos : 0 < μ.real B) {v w : α → ℝ} {m n t M : ℝ}
    (iv : IntegrableOn (fun x => (v x-m)^2) B μ) (iw : IntegrableOn (fun x => (w x-n)^2) B μ)
    (hv : (∫ x in B, (v x-m)^2 ∂μ) ≤ M*μ.real B)
    (hw : (∫ x in B, (w x-n)^2 ∂μ) ≤ M*μ.real B) (hM : 0 ≤ M)
    (alt : ∀ᵐ x ∂μ.restrict B, t ≤ v x ∨ t ≤ w x) :
    t-Real.sqrt (2*M+1) ≤ m ∨ t-Real.sqrt (2*M+1) ≤ n := by
  by_contra! bad
  let K := Real.sqrt (2*M+1)
  have sq : K^2 = 2*M+1 := Real.sq_sqrt (by linarith)
  have finite : μ B ≠ ⊤ := by intro h; simp [measureReal_def,h] at pos
  have ci : IntegrableOn (fun _ : α => K^2) B μ := integrableOn_const.mpr (Or.inr finite.lt_top)
  have pt : ∀ᵐ x ∂μ.restrict B, K^2 ≤ (v x-m)^2+(w x-n)^2 := by
    filter_upwards [alt] with x hx
    rcases hx with a|a
    · have d : K ≤ v x-m := by dsimp [K]; linarith [bad.1]
      linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) d 2,sq_nonneg (w x-n)]
    · have d : K ≤ w x-n := by dsimp [K]; linarith [bad.2]
      linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) d 2,sq_nonneg (v x-m)]
  have est := integral_mono_ae ci (show IntegrableOn (fun x => (v x-m)^2+(w x-n)^2) B μ from iv.add iw) pt
  rw [setIntegral_const,smul_eq_mul,integral_add iv iw,sq] at est
  linarith only [est,hv,hw,pos]

/-- A large logarithmic center controls the lower-end squared excess.
The logarithm is evaluated only where the shifted argument is positive. -/
theorem lower_excess_log_comparison {x a δ m T : ℝ} (ha : a ≤ x) (hd : 0 < δ) (hT : 0 < T)
    (mean : Real.log (2*δ)+T ≤ m) :
    (max ((-x)-(-a-δ)) 0)^2 ≤ (δ/T)^2*(Real.log (x-a+δ)-m)^2 := by
  by_cases low : x-a < δ
  · have p : 0 < x-a+δ := by linarith
    have l := Real.log_le_log p (show x-a+δ ≤ 2*δ by linarith)
    have gap : T ≤ m-Real.log (x-a+δ) := by linarith
    have mult := mul_le_mul_of_nonneg_left gap (div_nonneg hd.le hT.le)
    rw [div_mul_cancel₀ _ hT.ne'] at mult
    have mx : max ((-x)-(-a-δ)) 0 ≤ δ := max_le (by linarith) hd.le
    have sq := pow_le_pow_left₀ (le_max_right _ _) (mx.trans mult) 2
    rw [mul_pow] at sq
    convert sq using 1
    ring
  · rw [max_eq_right (by linarith : (-x)-(-a-δ) ≤ 0)]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using mul_nonneg (sq_nonneg (δ/T)) (sq_nonneg (Real.log (x-a+δ)-m))

/-- A regularization proportional to the interval width gives a prescribed
additive gap between its midpoint log and its endpoint log. -/
theorem log_width_fraction {K T : ℝ} (hK : 0 ≤ K) (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ W : ℝ, 0 < W →
      Real.log (2*(ε*W))+T ≤ Real.log (W/2)-K := by
  let ε := Real.exp (-(K+T))/4
  have ep : 0 < ε := by dsimp [ε]; positivity
  have bd : Real.exp (-(K+T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨ε,ep,by dsimp [ε]; linarith,fun W hp => ?_⟩
  rw [show 2*(ε*W) = (W/2)*Real.exp (-(K+T)) by dsimp [ε]; ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
  linarith

end
end Ericksen.Plane.RadialLift
