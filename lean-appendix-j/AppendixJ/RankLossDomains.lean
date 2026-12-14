import AppendixJ.ExceptionalCharts

namespace Ericksen.AppendixJ

/-- The positive-sign pivot is defined on the entire rank-loss divisor
at a simple nonzero spectrum. -/
theorem plus_pivot_units {s u b : ℂ} (s1 : s ≠ 1) (un : u ≠ 0)
    (plus : s*(u-1)*b + (s-u) = 0) :
    b-1 ≠ 0 ∧ s*b-1 ≠ 0 ∧ u = s*(b-1)/(s*b-1) := by
  have h : s*b-1 ≠ 0 := by
    intro bad
    apply s1
    linear_combination plus - (u-1)*bad
  refine ⟨?_, h, (eq_div_iff h).mpr (by linear_combination plus)⟩
  intro bad
  apply mul_ne_zero (sub_ne_zero.mpr s1) un
  linear_combination plus - s*(u-1)*bad

theorem minus_pivot_units {s u b : ℂ} (s1 : s ≠ 1) (un : u ≠ 0)
    (minus : s*(u-1)*b - (s-u) = 0) :
    b+1 ≠ 0 ∧ s*b+1 ≠ 0 ∧ u = s*(b+1)/(s*b+1) := by
  obtain ⟨h,k,_⟩ := plus_pivot_units (b := -b) s1 un (by linear_combination -minus)
  have nz : s*b+1 ≠ 0 := fun bad => k (by linear_combination -bad)
  exact ⟨fun bad => h (by linear_combination -bad), nz,
    (eq_div_iff nz).mpr (by linear_combination minus)⟩

/-- On either rank-loss divisor, a complex mixing angle has a real square.
The nonzero real square of b makes r positive even when a is imaginary. -/
theorem rank_loss_real {s u : ℝ} (pos : 0 < s) (u1 : u ≠ 1) (su : s ≠ u)
    {b : ℂ} (loss : (s : ℂ)*(u-1)*b + (s-u) = 0 ∨ (s : ℂ)*(u-1)*b - (s-u) = 0) :
    ∃ t : ℝ, b = t ∧ 0 < s*t^2 := by
  let x := (s-u)/(s*(u-1))
  have den := mul_ne_zero pos.ne' (sub_ne_zero.mpr u1)
  have nz : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr su) den
  have d : (s : ℂ)*(u-1) ≠ 0 := by exact_mod_cast den
  rcases loss with h | h
  · refine ⟨-x, ?_, by rw [neg_sq]; positivity⟩
    apply mul_left_cancel₀ d
    simp only [x,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_one,mul_neg,mul_div_cancel₀ _ d]
    linear_combination h
  · refine ⟨x, ?_, by positivity⟩
    apply mul_left_cancel₀ d
    simp only [x,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_one,mul_div_cancel₀ _ d]
    linear_combination h

theorem plus_extra_unit {s u : ℝ} (pos : 0 < s) (u1 : u ≠ 1) (su : s ≠ u)
    {b : ℂ} (plus : (s : ℂ)*(u-1)*b + (s-u) = 0) :
    122*((s : ℂ)*b^2)^2 + 161*((s : ℂ)*b^2) + 6 ≠ 0 := by
  obtain ⟨t,rfl,good⟩ := rank_loss_real pos u1 su (Or.inl plus)
  exact_mod_cast (show 0 < 122*(s*t^2)^2 + 161*(s*t^2) + 6 by positivity).ne'

/-- The exchange of the two planar labels preserves the negative-sign
collision equations and removes the exceptional value b = 11. -/
theorem minus_pole_exchange {s u b : ℂ} (hs : s = u^2) (ub : u*b = 1) (pole : b = 11) :
    s⁻¹ = (u/s)^2 ∧ u/s*b⁻¹ = 1 ∧ s⁻¹*(u/s-1)*b⁻¹ - (s⁻¹-u/s) = 0 ∧
      b⁻¹ = 1/11 ∧ b⁻¹ ≠ 11 := by
  have eq : u = 1/11 := by rw [pole] at ub; linear_combination ub / 11
  rw [hs, eq, pole]
  norm_num

end Ericksen.AppendixJ
