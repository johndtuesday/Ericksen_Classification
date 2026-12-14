import Ericksen.AxisExtension

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Cost of passing from the Euclidean squared gradient to the Fréchet
operator norm for the maximum norm on the five product coordinates. -/
theorem fderiv_norm_sq_le_cartesian {f : Space → ℝ} {p : Space} (h : DifferentiableAt ℝ f p) :
    ‖fderiv ℝ f p‖^2 ≤ 5*pairing (cartesianGradient f p) (cartesianGradient f p) := by
  let D := cartesianGradient f p
  have hn : 0 ≤ 5*pairing D D := mul_nonneg (by norm_num) (pairing_nonneg _)
  have bd : ‖fderiv ℝ f p‖ ≤ Real.sqrt (5*pairing D D) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have entry (i : Fin 4) : |v.1 i| ≤ ‖v‖ :=
      (norm_le_pi_norm v.1 i).trans (norm_fst_le _)
    have height : |v.2| ≤ ‖v‖ := norm_snd_le v
    have coord (t : ℝ) (ht : |t| ≤ ‖v‖) : t*t ≤ ‖v‖^2 := by
      simpa [sq_abs,←pow_two] using pow_le_pow_left₀ (abs_nonneg t) ht 2
    have vv : pairing v v ≤ 5*‖v‖^2 := by
      simp only [pairing,Fin.sum_univ_four]
      linarith [coord _ (entry 0),coord _ (entry 1),coord _ (entry 2),coord _ (entry 3),coord _ height]
    rw [Real.norm_eq_abs,←pairing_gradient_eq_fderiv h v]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hn]
    exact (pairing_sq_le v D).trans ((mul_le_mul_of_nonneg_right vv (pairing_nonneg D)).trans_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) bd 2).trans_eq (Real.sq_sqrt hn)

/-- Squared derivative cost of a compact multiplier times the axis-cutoff
gradient. Every radius uses the same K, including when the support meets the axis. -/
theorem axis_cutoff_square_energy {η : Space → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε →
      let f := fun p => (η p)^2 * ‖fderiv ℝ (axisCutoff ε) p‖^2
      Integrable f ∧ (∫ p, f p) ≤ K*ε^2 := by
  obtain ⟨L,T,hL,hT,height,bd⟩ := compact_test_bounds hη.continuous hc
  obtain ⟨B,hB,grad⟩ := axis_cutoff_gradient_shell
  refine ⟨512*L*(5*T^2*B^2),by positivity,?_⟩
  intro ε he f
  have diff := axisCutoff_smooth he
  have int : Integrable f :=
    ((hη.continuous.pow 2).mul (((diff.continuous_fderiv (by simp)).norm).pow 2)).integrable_of_hasCompactSupport
      ((hc.comp_left (g := fun t : ℝ => t^2) (by norm_num)).mul_right)
  refine ⟨int,?_⟩
  have off (p : Space) (hp : p ∉ cutoffShell ε L) : f p = 0 := by
    by_cases mem : p ∈ tsupport η
    · have out : radius p.1 < ε ∨ 2*ε < radius p.1 := by
        by_cases low : ε ≤ radius p.1
        · exact Or.inr (lt_of_not_ge fun high => hp ⟨low,high,height p mem⟩)
        · exact Or.inl (lt_of_not_ge low)
      have zero : fderiv ℝ (axisCutoff ε) p = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [← pairing_gradient_eq_fderiv ((diff.differentiable (by simp)).differentiableAt) v]
        exact cutoff_derivative_zero_outside he out v
      simp [f,zero]
    · simp [f,image_eq_zero_of_nmem_tsupport mem]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero off]
  apply (le_abs_self _).trans
  apply shell_integral_bound f he hL.le (by positivity)
  intro p hp
  have ds := (fderiv_norm_sq_le_cartesian ((diff.differentiable (by simp)).differentiableAt (x := p))).trans
    (mul_le_mul_of_nonneg_left (grad he L p hp) (by norm_num : (0:ℝ)≤5))
  have b : (η p)^2 ≤ T^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bd p) 2
  rw [abs_of_nonneg (show 0 ≤ f p from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul b ds (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end
end Ericksen.Plane.RadialLift
