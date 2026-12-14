import AppendixJ.ThirdAngles

namespace Ericksen.AppendixJ.Third
open Polynomial Angle
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

/-- Eliminate the common root of two quadratics without dividing by
either leading coefficient or by their first subresultant. -/
theorem common_quadratics {A B C D E F t : ℂ}
    (h : (A*t+B)*t+C = 0) (k : (D*t+E)*t+F = 0) :
    (A*E-D*B)*(B*F-E*C) - (A*F-D*C)^2 = 0 := by
  let x := A*E-D*B
  let y := A*F-D*C
  have l : x*t+y = 0 := by unfold x y; linear_combination A*k-D*h
  have r : y*t+(B*F-E*C) = 0 := by
    unfold x y at l
    unfold y
    linear_combination t*l-E*h+B*k
  change x*(B*F-E*C)-y^2 = 0
  linear_combination x*r-y*l

def obstructionSwap (s u : ℂ) :=
  16*s*u*(s-1)^2*(u*(s-1)^2+2*s*(u-1)^2+2*(s-u)^2)

theorem exchange_alt {s u b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0) :
    s^2*b^2*(alt s⁻¹ (u/s)).eval b⁻¹ =
    (3*s*(u-1)*b+(-s*u-3*s+3*u+1))*b+(1-u) := by
  simp only [alt,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    (-(b⁻¹)^2*(s⁻¹)*b^2*s*u + (b⁻¹)^2*(s⁻¹)*b^2*s - (b⁻¹)^2*b^2*u + (b⁻¹)^2*b^2 + 3*(b⁻¹)*(s⁻¹)*b^2*s*u +
    (b⁻¹)*(s⁻¹)*b^2*s - (b⁻¹)*b^2*s*u - 3*(b⁻¹)*b^2*s + 3*(b⁻¹)*b^2*u + (b⁻¹)*b^2 + 3*b^2*s*u - 3*b^2*s) *
    (mul_inv_cancel₀ hs) + (-(b⁻¹)*b*u + (b⁻¹)*b - b*s*u - 3*b*s + 3*b*u + b - u + 1) * (mul_inv_cancel₀
    hb)

theorem both_fail {s u b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0)
    (h : (alt s u).eval b = 0) (k : (alt s⁻¹ (u/s)).eval b⁻¹ = 0) :
    obstructionSwap s u = 0 := by
  have v := (exchange_alt (u := u) hs hb).symm
  rw [k,mul_zero] at v
  simp only [alt,eval_step,eval_C] at h
  have eq := common_quadratics h v
  unfold obstructionSwap
  linear_combination eq

/-- Keep the independent cut on both charts. One of its two extra
pivots must work on a positive simple spectrum. -/
theorem swap_cover {s u : ℝ} {b : ℂ} (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (hb : b ≠ 0) :
    (alt s u).eval b ≠ 0 ∨ (alt (s : ℂ)⁻¹ (u/s)).eval b⁻¹ ≠ 0 := by
  by_contra! f
  have n : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have z := both_fail n hb f.1 f.2
  unfold obstructionSwap at z
  have sq := sq_pos_of_ne_zero (sub_ne_zero.mpr s1)
  have pos : 0 < 16*s*u*(s-1)^2*(u*(s-1)^2+2*s*(u-1)^2+2*(s-u)^2) := by positivity
  exact pos.ne' (by exact_mod_cast z)

end
end Ericksen.AppendixJ.Third
