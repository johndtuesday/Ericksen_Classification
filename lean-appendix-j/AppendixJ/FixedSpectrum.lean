import AppendixJ.OrdinaryAngle

namespace Ericksen.AppendixJ
open Polynomial

/-- Algebraic input from cylinder-angle-relative at one *fixed* admissible
spectrum and axial label. The pivot product includes every denominator of the
chosen construction. The obstruction numerator and denominator are specialized
polynomials in the mixing coordinate a, not polynomials over a generic spectrum. -/
structure FixedAngleInput where
  pivots : ℂ[X]
  numerator : ℂ[X]
  denominator : ℂ[X]
  B : ℂ → ℂ
  C : ℂ → ℂ
  k : ℂ → ℂ
  pivots_ne : pivots ≠ 0
  numerator_ne : numerator ≠ 0
  denominator_ne : denominator ≠ 0
  obstruction : ∀ a : ℂ, a ≠ 0 → pivots.eval a ≠ 0 → denominator.eval a ≠ 0 →
    (k a ^ 2 - B a * k a + C a) * denominator.eval a = numerator.eval a

/-- On each line one can take an ordinary finite angle *after* fixing the
spectrum. The quadratic–cubic tangent equations then isolate their two
remaining variables. Inferring ambient local dimension also uses the cuts. -/
theorem ordinary_point_at_fixed_spectrum (input : FixedAngleInput) :
    ∃ a : ℂ, a ≠ 0 ∧ input.pivots.eval a ≠ 0 ∧ input.denominator.eval a ≠ 0 ∧
      ∀ x t : ℂ, x^2 + input.B a*x*t + input.C a*t^2 = 0 →
        t^2*(x+input.k a*t) = 0 → x = 0 ∧ t = 0 := by
  let p := X * input.pivots * input.denominator * input.numerator
  have pn : p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero input.pivots_ne)
    input.denominator_ne) input.numerator_ne
  obtain ⟨a, ha⟩ := Infinite.exists_not_mem_finset p.roots.toFinset
  have hv : p.eval a ≠ 0 := by simpa [mem_roots pn, IsRoot.def] using ha
  simp only [p, eval_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hv
  obtain ⟨⟨⟨an, piv⟩, den⟩, num⟩ := hv
  refine ⟨a, an, piv, den, fun x t q c => conic_cubic_isolation q c ?_⟩
  intro h
  exact num (by simpa [h] using (input.obstruction a an piv den).symm)

end Ericksen.AppendixJ
