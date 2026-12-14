import Ericksen.NonlinearFluxTest

namespace Ericksen.Plane.RadialLift
open Set Filter Topology
noncomputable section

/-- Bounded extension of a reciprocal from the nonnegative half-line. The
reflected branch has the same first derivative at the join. -/
def reciprocalProfile (δ t : ℝ) : ℝ :=
  if 0 ≤ t then 1/(δ+t) else 2/δ - 1/(δ-t)

theorem reciprocalProfile_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (reciprocalProfile δ) (-(1/(δ+|t|)^2)) t := by
  have right (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y => 1/(δ+y)) (-(1/(δ+x)^2)) x := by
    have nz : δ+x ≠ 0 := (add_pos_of_pos_of_nonneg hδ hx).ne'
    simpa [neg_div] using (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_add δ) nz
  have left (x : ℝ) (hx : x ≤ 0) :
      HasDerivAt (fun y => 2/δ - 1/(δ-y)) (-(1/(δ-x)^2)) x := by
    have nz : δ-x ≠ 0 := (show 0 < δ-x by linarith).ne'
    simpa using (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_sub δ) nz).const_sub (2/δ))
  have lefteq (x : ℝ) (hx : x ≤ 0) : reciprocalProfile δ x = 2/δ - 1/(δ-x) := by
    rcases lt_or_eq_of_le hx with lt | rfl
    · simp [reciprocalProfile,not_le.mpr lt]
    · simp [reciprocalProfile]; ring
  rcases lt_trichotomy t 0 with neg | rfl | pos
  · rw [abs_of_neg neg,←sub_eq_add_neg]
    exact (left t neg.le).congr_of_eventuallyEq ((eventually_lt_nhds neg).mono fun x hx => lefteq x hx.le)
  · simp only [abs_zero,add_zero]
    have dl : HasDerivWithinAt (reciprocalProfile δ) (-(1/δ^2)) (Iic 0) 0 :=
      (by simpa using (left 0 le_rfl).hasDerivWithinAt :
        HasDerivWithinAt (fun y => 2/δ - 1/(δ-y)) (-(1/δ^2)) (Iic 0) 0).congr_of_mem lefteq (Set.right_mem_Iic)
    have dr : HasDerivWithinAt (reciprocalProfile δ) (-(1/δ^2)) (Ici 0) 0 :=
      (by simpa using (right 0 le_rfl).hasDerivWithinAt :
        HasDerivWithinAt (fun y => 1/(δ+y)) (-(1/δ^2)) (Ici 0) 0).congr_of_mem
          (fun x hx => if_pos (show 0 ≤ x from hx)) Set.left_mem_Ici
    simpa [Iic_union_Ici] using dl.union dr
  · rw [abs_of_pos pos]
    exact (right t pos.le).congr_of_eventuallyEq ((eventually_gt_nhds pos).mono fun _ hx => if_pos hx.le)

/-- A globally admissible nonlinear test for a locally nonnegative shift.
The value and derivative agree with the reciprocal at the endpoint as well. -/
theorem shifted_reciprocal_test (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ t, |F t| ≤ 2/δ) ∧
    (∀ t, |deriv F t| ≤ 1/δ^2) ∧
    ∀ t, a ≤ t → F t = 1/(t-a+δ) ∧ deriv F t = -(F t)^2 := by
  let F := fun t => reciprocalProfile δ (t-a)
  have der (t : ℝ) : HasDerivAt F (-(1/(δ+|t-a|)^2)) t := by
    simpa [F] using (reciprocalProfile_hasDerivAt hδ (t-a)).comp t ((hasDerivAt_id t).sub_const a)
  have smooth : ContDiff ℝ 1 F := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (der t).differentiableAt,?_⟩
    simp_rw [show deriv F = fun t => -(1/(δ+|t-a|)^2) from funext fun t => (der t).deriv]
    exact (continuous_const.div ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 2)
      (fun x => pow_ne_zero 2 (add_pos_of_pos_of_nonneg hδ (abs_nonneg _)).ne')).neg
  refine ⟨F,smooth,?_,?_,?_⟩
  · intro t
    have pos : 0 < δ+|t-a| := add_pos_of_pos_of_nonneg hδ (abs_nonneg _)
    have upper := one_div_le_one_div_of_le hδ (le_add_of_nonneg_right (abs_nonneg (t-a)))
    change |reciprocalProfile δ (t-a)| ≤ 2/δ
    by_cases active : 0 ≤ t-a
    · rw [reciprocalProfile,if_pos active,←abs_of_nonneg active,abs_of_pos (one_div_pos.mpr pos)]
      exact upper.trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
    · have neg := lt_of_not_ge active
      rw [abs_of_neg neg,←sub_eq_add_neg] at pos upper
      rw [reciprocalProfile,if_neg active,abs_le]
      have same : 2/δ = 2*(1/δ) := by ring
      rw [same]
      constructor <;> linarith [one_div_pos.mpr pos,one_div_pos.mpr hδ]
  · intro t
    rw [(der t).deriv,abs_neg,abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (le_add_of_nonneg_right (abs_nonneg _)) 2)
  · intro t h
    have nonneg := sub_nonneg.mpr h
    rw [(der t).deriv]
    change reciprocalProfile δ (t-a) = _ ∧ _ = -(reciprocalProfile δ (t-a))^2
    rw [reciprocalProfile,if_pos nonneg,abs_of_nonneg nonneg,add_comm δ (t-a)]
    simp [div_pow]

end
end Ericksen.Plane.RadialLift
