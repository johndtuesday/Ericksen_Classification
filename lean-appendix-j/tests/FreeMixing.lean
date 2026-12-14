import AppendixJ.RelativeSection
import Mathlib.Tactic

/-- The counterexample printed after J.S5. On the central fibre the leading
square has only its zero solution. Every joint neighborhood still meets the
diagonal branch, and on that branch the error is quadratic rather than cubic. -/
example (r : ℝ) (hr : 0 < r) :
    ∃ α y : ℝ, |α| < r ∧ |y| < r ∧ y ≠ 0 ∧ y*(y-α) = 0 ∧
      |y*(y-α)-y^2| = |y|^2 := by
  refine ⟨r/2, r/2, ?_⟩
  rw [abs_of_pos (by positivity : 0 < r/2)]
  simp [hr.ne', abs_of_nonneg (sq_nonneg (r/2))]
  exact hr
