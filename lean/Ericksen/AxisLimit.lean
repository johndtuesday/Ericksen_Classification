import Ericksen.AxisTestTerms

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Multiplying an integrable test term by the transverse cutoff preserves its
integral in the limit. The axis may carry arbitrary pointwise values. -/
theorem integral_cutoff_tendsto {f : Space → ℝ} (hf : Integrable f) :
    Tendsto (fun ε : ℝ => ∫ p, axisCutoff ε p * f p) (𝓝[>] 0) (𝓝 (∫ p, f p)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (axisCutoff_smooth he).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs (axisCutoff ε p), abs_of_nonneg (show 0 ≤ axisCutoff ε p from Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · exact hf.norm
  · filter_upwards [ae_positive_radius] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show 0 < radius p.1 / 2 by positivity)).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with ε he hsmall
    rw [axisCutoff_one he (by linarith : 2*ε ≤ radius p.1),one_mul]

/-- The punctured integration-by-parts identity with the explicit cutoff
suffices for the uncut constitutive test. The displayed balance is an input. -/
theorem flux_test_of_cutoff_balance {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    {H C L T : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hbound : ∀ p, |φ p| ≤ T)
    (balance : ∀ ε : ℝ, 0 < ε →
      (∫ p, axisCutoff ε p * pairing (constitutiveField A ψ p) (cartesianGradient φ p)) =
      -(∫ p in cutoffShell ε L, φ p * pairing (constitutiveField A ψ p) (cartesianGradient (axisCutoff ε) p))) :
    (∫ p, pairing (constitutiveField A ψ p) (cartesianGradient φ p)) = 0 := by
  have left := integral_cutoff_tendsto (weak_test_integrability hH hC ha bound hψ grad hφ hc).2
  have right := (cutoff_flux_tendsto A ψ hH hC hL hT bound
    (hψ.differentiableOn (by norm_num)) grad φ hbound).neg
  apply tendsto_nhds_unique left
  rw [neg_zero] at right
  apply right.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (balance ε he).symm

/-- The two cutoff bulk terms converge to the two distributional-gradient
terms. The explicit shell error vanishes. Only the punctured balance is assumed. -/
theorem gradient_test_of_cutoff_balance {ψ : P → ℝ} {C L T : ℝ} (hC : 0 ≤ C)
    (hL : 0 < L) (hT : 0 ≤ T) (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (grad : halfPlaneGradientBound ψ C) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (bound : ∀ p, |φ p| ≤ T) (v : Space)
    (balance : ∀ ε : ℝ, 0 < ε →
      (∫ p, axisCutoff ε p * (scalarLift ψ p * pairing v (cartesianGradient φ p))) +
      (∫ p, axisCutoff ε p * (φ p * pairing v (cartesianGradient (scalarLift ψ) p))) =
      -(∫ p in cutoffShell ε L, φ p * scalarLift ψ p * pairing v (cartesianGradient (axisCutoff ε) p))) :
    (∫ p, scalarLift ψ p * pairing v (cartesianGradient φ p)) =
    -(∫ p, φ p * pairing v (cartesianGradient (scalarLift ψ) p)) := by
  have ints := (weak_test_integrability (A := fun _ _ _ => 0) (H := 0) le_rfl hC
    (fun _ _ => continuousOn_const) (fun _ _ _ _ => by simp) hψ grad hφ hc).1 v
  have left := (integral_cutoff_tendsto ints.1).add (integral_cutoff_tendsto ints.2)
  have right := (cutoff_phase_tendsto hC hL hT (hψ.differentiableOn (by norm_num)) grad φ bound v).neg
  rw [neg_zero] at right
  apply eq_neg_of_add_eq_zero_left
  apply tendsto_nhds_unique left
  apply right.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (balance ε he).symm

end
end Ericksen.Plane.RadialLift
