import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- J.7.3 uses H = s − u and G± = s(u−1)b ± H. A simple spectrum prevents
simultaneous rank loss, including at nonreal mixing. -/
theorem rank_divisors_disjoint {s u b : ℂ} (distinct : s ≠ u)
    (plus : s*(u-1)*b + (s-u) = 0) : s*(u-1)*b - (s-u) ≠ 0 := by
  intro minus
  apply distinct
  linear_combination (plus - minus) / 2

theorem plus_collision {s u b : ℂ} (simple : s ≠ 1)
    (plus : s*(u-1)*b + (s-u) = 0) (collision : s*b^2 = 1) :
    s = u^2 ∧ u*b = -1 := by
  have nz : 1-b ≠ 0 := by
    intro h
    have : b = 1 := by linear_combination -h
    exact simple (by simpa [this] using collision)
  have prod : (1-b)*(1+u*b) = 0 := by
    linear_combination b^2 * plus - ((u-1)*b + 1) * collision
  have ub : u*b = -1 := by linear_combination (mul_eq_zero.mp prod).resolve_left nz
  refine ⟨?_, ub⟩
  calc s = s*(u*b)^2 := by rw [ub]; ring
       _ = u^2*(s*b^2) := by ring
       _ = _ := by rw [collision, mul_one]

theorem minus_collision {s u b : ℂ} (simple : s ≠ 1)
    (minus : s*(u-1)*b - (s-u) = 0) (collision : s*b^2 = 1) :
    s = u^2 ∧ u*b = 1 := by
  have nz : b+1 ≠ 0 := by
    intro h
    have : b = -1 := by linear_combination h
    exact simple (by simpa [this] using collision)
  have prod : (b+1)*(u*b-1) = 0 := by
    linear_combination b^2 * minus - ((u-1)*b - 1) * collision
  have ub : u*b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)
  refine ⟨?_, ub⟩
  calc s = s*(u*b)^2 := by rw [ub]; ring
       _ = u^2*(s*b^2) := by ring
       _ = _ := by rw [collision, mul_one]

/-- The final endpoint witness at h = 2 has no pole at a positive spectrum.
The resultant cover and the eight power memberships are certificate inputs. -/
theorem endpoint_pivot_positive {s u : ℝ} (pos : 0 < s) (gap : s = 2*u-1) :
    0 < 17447*u-4688 := by linarith

end Ericksen.AppendixJ
