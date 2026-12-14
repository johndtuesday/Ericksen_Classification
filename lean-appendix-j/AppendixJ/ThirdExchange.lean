import AppendixJ.ThirdAngles

namespace Ericksen.AppendixJ.Third
open Polynomial Angle
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

variable {s u b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0)
include hs hb

/- Exchange of the planar labels takes (s,u,b) to (1/s,u/s,1/b).
Clear only the units s and b. The common exceptional set is unchanged. -/

theorem exchange_gp (u : ℂ) :
    s^2 * b^1 * (Angle.gp s⁻¹ (u/s)).eval b⁻¹ = -(Angle.gp s u).eval b := by
  simp only [Angle.gp,H,eval_step,eval_C]
  field_simp
  ring

theorem exchange_gm (u : ℂ) :
    s^2 * b^1 * (Angle.gm s⁻¹ (u/s)).eval b⁻¹ = (Angle.gm s u).eval b := by
  simp only [Angle.gm,H,eval_step,eval_C]
  field_simp
  ring

theorem exchange_cross (u : ℂ) :
    s^1 * b^1 * (Angle.cross s⁻¹ (u/s)).eval b⁻¹ = (Angle.cross s u).eval b := by
  simp only [Angle.cross,H,eval_step,eval_C]
  field_simp
  ring

theorem exchange_D (u : ℂ) :
    s^3 * b^2 * (Angle.D s⁻¹ (u/s)).eval b⁻¹ = -(Angle.D s u).eval b := by
  simp only [Angle.D,H,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    (-(b⁻¹)^2*(s⁻¹)^2*b^2*s^2*u^2 + (b⁻¹)^2*(s⁻¹)^2*b^2*s^2*u + (b⁻¹)^2*(s⁻¹)*b^2*s^2*u -
    (b⁻¹)^2*(s⁻¹)*b^2*s^2 - (b⁻¹)^2*(s⁻¹)*b^2*s*u^2 + (b⁻¹)^2*(s⁻¹)*b^2*s*u + (b⁻¹)^2*b^2*s*u -
    (b⁻¹)^2*b^2*s - (b⁻¹)^2*b^2*u^2 + (b⁻¹)^2*b^2*u + (b⁻¹)*(s⁻¹)^2*b^2*s^2*u^2/3 -
    (b⁻¹)*(s⁻¹)*b^2*s^2*u^2/3 - (b⁻¹)*(s⁻¹)*b^2*s^2/3 + (b⁻¹)*(s⁻¹)*b^2*s*u^2/3 + (b⁻¹)*b^2*s^2/3 -
    (b⁻¹)*b^2*s*u^2/3 - (b⁻¹)*b^2*s/3 + (b⁻¹)*b^2*u^2/3 + (s⁻¹)*b^2*s^2*u^2 - (s⁻¹)*b^2*s^2*u - b^2*s^2*u
    + b^2*s^2 + b^2*s*u^2 - b^2*s*u) * (mul_inv_cancel₀ hs) + ((b⁻¹)*b*s*u - (b⁻¹)*b*s - (b⁻¹)*b*u^2 +
    (b⁻¹)*b*u + b*s^2/3 - b*s*u^2/3 - b*s/3 + b*u^2/3 + s*u - s - u^2 + u) * (mul_inv_cancel₀ hb)

theorem exchange_J (u : ℂ) :
    s^3 * b^2 * (Angle.J s⁻¹ (u/s)).eval b⁻¹ = (Angle.J s u).eval b := by
  simp only [Angle.J,H,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    (-(b⁻¹)^2*(s⁻¹)^2*b^2*s^2*u^2 + (b⁻¹)^2*(s⁻¹)^2*b^2*s^2*u + (b⁻¹)^2*(s⁻¹)*b^2*s^2*u -
    (b⁻¹)^2*(s⁻¹)*b^2*s^2 - (b⁻¹)^2*(s⁻¹)*b^2*s*u^2 + (b⁻¹)^2*(s⁻¹)*b^2*s*u + (b⁻¹)^2*b^2*s*u -
    (b⁻¹)^2*b^2*s - (b⁻¹)^2*b^2*u^2 + (b⁻¹)^2*b^2*u - (b⁻¹)*(s⁻¹)^2*b^2*s^2*u^2 -
    (b⁻¹)*(s⁻¹)^2*b^2*s^2*u/3 - (b⁻¹)*(s⁻¹)*b^2*s^2*u^2 + 14*(b⁻¹)*(s⁻¹)*b^2*s^2*u/3 - (b⁻¹)*(s⁻¹)*b^2*s^2
    - (b⁻¹)*(s⁻¹)*b^2*s*u^2 - (b⁻¹)*(s⁻¹)*b^2*s*u/3 - (b⁻¹)*b^2*s^2*u/3 - (b⁻¹)*b^2*s^2 - (b⁻¹)*b^2*s*u^2
    + 14*(b⁻¹)*b^2*s*u/3 - (b⁻¹)*b^2*s - (b⁻¹)*b^2*u^2 - (b⁻¹)*b^2*u/3 - (s⁻¹)*b^2*s^2*u^2 +
    (s⁻¹)*b^2*s^2*u + b^2*s^2*u - b^2*s^2 - b^2*s*u^2 + b^2*s*u) * (mul_inv_cancel₀ hs) + ((b⁻¹)*b*s*u -
    (b⁻¹)*b*s - (b⁻¹)*b*u^2 + (b⁻¹)*b*u - b*s^2*u/3 - b*s^2 - b*s*u^2 + 14*b*s*u/3 - b*s - b*u^2 - b*u/3 +
    s*u - s - u^2 + u) * (mul_inv_cancel₀ hb)

theorem exchange_L (u : ℂ) :
    s^4 * b^4 * (Angle.L s⁻¹ (u/s)).eval b⁻¹ = (Angle.L s u).eval b := by
  simp only [Angle.L,H,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    (-(b⁻¹)^4*(s⁻¹)^3*b^4*s^3*u^2 + (b⁻¹)^4*(s⁻¹)^3*b^4*s^3*u + (b⁻¹)^4*(s⁻¹)^2*b^4*s^3*u -
    (b⁻¹)^4*(s⁻¹)^2*b^4*s^3 - (b⁻¹)^4*(s⁻¹)^2*b^4*s^2*u^2 + (b⁻¹)^4*(s⁻¹)^2*b^4*s^2*u +
    (b⁻¹)^4*(s⁻¹)*b^4*s^2*u - (b⁻¹)^4*(s⁻¹)*b^4*s^2 - (b⁻¹)^4*(s⁻¹)*b^4*s*u^2 + (b⁻¹)^4*(s⁻¹)*b^4*s*u +
    (b⁻¹)^4*b^4*s*u - (b⁻¹)^4*b^4*s - (b⁻¹)^4*b^4*u^2 + (b⁻¹)^4*b^4*u + (b⁻¹)^3*(s⁻¹)^3*b^4*s^3*u^2 -
    2*(b⁻¹)^3*(s⁻¹)^3*b^4*s^3*u/9 - (b⁻¹)^3*(s⁻¹)^2*b^4*s^3*u^2 + 4*(b⁻¹)^3*(s⁻¹)^2*b^4*s^3*u/9 -
    (b⁻¹)^3*(s⁻¹)^2*b^4*s^3 + (b⁻¹)^3*(s⁻¹)^2*b^4*s^2*u^2 - 2*(b⁻¹)^3*(s⁻¹)^2*b^4*s^2*u/9 -
    2*(b⁻¹)^3*(s⁻¹)*b^4*s^3*u/9 + (b⁻¹)^3*(s⁻¹)*b^4*s^3 - (b⁻¹)^3*(s⁻¹)*b^4*s^2*u^2 +
    4*(b⁻¹)^3*(s⁻¹)*b^4*s^2*u/9 - (b⁻¹)^3*(s⁻¹)*b^4*s^2 + (b⁻¹)^3*(s⁻¹)*b^4*s*u^2 -
    2*(b⁻¹)^3*(s⁻¹)*b^4*s*u/9 - 2*(b⁻¹)^3*b^4*s^2*u/9 + (b⁻¹)^3*b^4*s^2 - (b⁻¹)^3*b^4*s*u^2 +
    4*(b⁻¹)^3*b^4*s*u/9 - (b⁻¹)^3*b^4*s + (b⁻¹)^3*b^4*u^2 - 2*(b⁻¹)^3*b^4*u/9 -
    2*(b⁻¹)^2*(s⁻¹)^3*b^4*s^3*u^2/9 + 22*(b⁻¹)^2*(s⁻¹)^2*b^4*s^3*u^2/9 - 2*(b⁻¹)^2*(s⁻¹)^2*b^4*s^3*u -
    2*(b⁻¹)^2*(s⁻¹)^2*b^4*s^3/9 - 2*(b⁻¹)^2*(s⁻¹)^2*b^4*s^2*u^2/9 - 2*(b⁻¹)^2*(s⁻¹)*b^4*s^3*u^2/9 -
    2*(b⁻¹)^2*(s⁻¹)*b^4*s^3*u + 22*(b⁻¹)^2*(s⁻¹)*b^4*s^3/9 + 22*(b⁻¹)^2*(s⁻¹)*b^4*s^2*u^2/9 -
    2*(b⁻¹)^2*(s⁻¹)*b^4*s^2*u - 2*(b⁻¹)^2*(s⁻¹)*b^4*s^2/9 - 2*(b⁻¹)^2*(s⁻¹)*b^4*s*u^2/9 -
    2*(b⁻¹)^2*b^4*s^3/9 - 2*(b⁻¹)^2*b^4*s^2*u^2/9 - 2*(b⁻¹)^2*b^4*s^2*u + 22*(b⁻¹)^2*b^4*s^2/9 +
    22*(b⁻¹)^2*b^4*s*u^2/9 - 2*(b⁻¹)^2*b^4*s*u - 2*(b⁻¹)^2*b^4*s/9 - 2*(b⁻¹)^2*b^4*u^2/9 -
    (b⁻¹)*(s⁻¹)^2*b^4*s^3*u^2 - 2*(b⁻¹)*(s⁻¹)^2*b^4*s^3*u/9 + (b⁻¹)*(s⁻¹)*b^4*s^3*u^2 +
    4*(b⁻¹)*(s⁻¹)*b^4*s^3*u/9 + (b⁻¹)*(s⁻¹)*b^4*s^3 - (b⁻¹)*(s⁻¹)*b^4*s^2*u^2 - 2*(b⁻¹)*(s⁻¹)*b^4*s^2*u/9
    - 2*(b⁻¹)*b^4*s^3*u/9 - (b⁻¹)*b^4*s^3 + (b⁻¹)*b^4*s^2*u^2 + 4*(b⁻¹)*b^4*s^2*u/9 + (b⁻¹)*b^4*s^2 -
    (b⁻¹)*b^4*s*u^2 - 2*(b⁻¹)*b^4*s*u/9 - (s⁻¹)*b^4*s^3*u^2 + (s⁻¹)*b^4*s^3*u + b^4*s^3*u - b^4*s^3 -
    b^4*s^2*u^2 + b^4*s^2*u) * (mul_inv_cancel₀ hs) + ((b⁻¹)^3*b^3*s*u - (b⁻¹)^3*b^3*s - (b⁻¹)^3*b^3*u^2 +
    (b⁻¹)^3*b^3*u - 2*(b⁻¹)^2*b^3*s^2*u/9 + (b⁻¹)^2*b^3*s^2 - (b⁻¹)^2*b^3*s*u^2 + 4*(b⁻¹)^2*b^3*s*u/9 -
    (b⁻¹)^2*b^3*s + (b⁻¹)^2*b^3*u^2 - 2*(b⁻¹)^2*b^3*u/9 + (b⁻¹)^2*b^2*s*u - (b⁻¹)^2*b^2*s -
    (b⁻¹)^2*b^2*u^2 + (b⁻¹)^2*b^2*u - 2*(b⁻¹)*b^3*s^3/9 - 2*(b⁻¹)*b^3*s^2*u^2/9 - 2*(b⁻¹)*b^3*s^2*u +
    22*(b⁻¹)*b^3*s^2/9 + 22*(b⁻¹)*b^3*s*u^2/9 - 2*(b⁻¹)*b^3*s*u - 2*(b⁻¹)*b^3*s/9 - 2*(b⁻¹)*b^3*u^2/9 -
    2*(b⁻¹)*b^2*s^2*u/9 + (b⁻¹)*b^2*s^2 - (b⁻¹)*b^2*s*u^2 + 4*(b⁻¹)*b^2*s*u/9 - (b⁻¹)*b^2*s +
    (b⁻¹)*b^2*u^2 - 2*(b⁻¹)*b^2*u/9 + (b⁻¹)*b*s*u - (b⁻¹)*b*s - (b⁻¹)*b*u^2 + (b⁻¹)*b*u - 2*b^3*s^3*u/9 -
    b^3*s^3 + b^3*s^2*u^2 + 4*b^3*s^2*u/9 + b^3*s^2 - b^3*s*u^2 - 2*b^3*s*u/9 - 2*b^2*s^3/9 -
    2*b^2*s^2*u^2/9 - 2*b^2*s^2*u + 22*b^2*s^2/9 + 22*b^2*s*u^2/9 - 2*b^2*s*u - 2*b^2*s/9 - 2*b^2*u^2/9 -
    2*b*s^2*u/9 + b*s^2 - b*s*u^2 + 4*b*s*u/9 - b*s + b*u^2 - 2*b*u/9 + s*u - s - u^2 + u) *
    (mul_inv_cancel₀ hb)

theorem exchange_E3 (u : ℂ) :
    s^3 * b^3 * (Angle.E3 s⁻¹ (u/s)).eval b⁻¹ = -(Angle.E3 s u).eval b := by
  simp only [Angle.E3,H,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    ((b⁻¹)^3*(s⁻¹)^2*b^3*s^2*u - (b⁻¹)^3*(s⁻¹)*b^3*s^2 + (b⁻¹)^3*(s⁻¹)*b^3*s*u - (b⁻¹)^3*b^3*s +
    (b⁻¹)^3*b^3*u - (b⁻¹)^2*(s⁻¹)^2*b^3*s^2*u/3 + 4*(b⁻¹)^2*(s⁻¹)*b^3*s^2*u/3 - 4*(b⁻¹)^2*(s⁻¹)*b^3*s^2/3
    - (b⁻¹)^2*(s⁻¹)*b^3*s*u/3 + (b⁻¹)^2*b^3*s^2/3 + 4*(b⁻¹)^2*b^3*s*u/3 - 4*(b⁻¹)^2*b^3*s/3 -
    (b⁻¹)^2*b^3*u/3 - 4*(b⁻¹)*(s⁻¹)*b^3*s^2*u/3 - (b⁻¹)*(s⁻¹)*b^3*s^2/3 + (b⁻¹)*b^3*s^2*u/3 +
    4*(b⁻¹)*b^3*s^2/3 - 4*(b⁻¹)*b^3*s*u/3 - (b⁻¹)*b^3*s/3 - b^3*s^2*u + b^3*s^2) * (mul_inv_cancel₀ hs) +
    (-(b⁻¹)^2*b^2*s + (b⁻¹)^2*b^2*u + (b⁻¹)*b^2*s^2/3 + 4*(b⁻¹)*b^2*s*u/3 - 4*(b⁻¹)*b^2*s/3 -
    (b⁻¹)*b^2*u/3 - (b⁻¹)*b*s + (b⁻¹)*b*u + b^2*s^2*u/3 + 4*b^2*s^2/3 - 4*b^2*s*u/3 - b^2*s/3 + b*s^2/3 +
    4*b*s*u/3 - 4*b*s/3 - b*u/3 - s + u) * (mul_inv_cancel₀ hb)

theorem exchange_E4 (u : ℂ) :
    s^4 * b^4 * (Angle.E4 s⁻¹ (u/s)).eval b⁻¹ = (Angle.E4 s u).eval b := by
  simp only [Angle.E4,H,eval_step,eval_C,div_eq_mul_inv]
  linear_combination
    (-(b⁻¹)^4*(s⁻¹)^3*b^4*s^3*u^2 + (b⁻¹)^4*(s⁻¹)^3*b^4*s^3*u + (b⁻¹)^4*(s⁻¹)^2*b^4*s^3*u -
    (b⁻¹)^4*(s⁻¹)^2*b^4*s^3 - (b⁻¹)^4*(s⁻¹)^2*b^4*s^2*u^2 + (b⁻¹)^4*(s⁻¹)^2*b^4*s^2*u +
    (b⁻¹)^4*(s⁻¹)*b^4*s^2*u - (b⁻¹)^4*(s⁻¹)*b^4*s^2 - (b⁻¹)^4*(s⁻¹)*b^4*s*u^2 + (b⁻¹)^4*(s⁻¹)*b^4*s*u +
    (b⁻¹)^4*b^4*s*u - (b⁻¹)^4*b^4*s - (b⁻¹)^4*b^4*u^2 + (b⁻¹)^4*b^4*u + (b⁻¹)^3*(s⁻¹)^3*b^4*s^3*u^2 -
    (b⁻¹)^3*(s⁻¹)^3*b^4*s^3*u/4 - (b⁻¹)^3*(s⁻¹)^2*b^4*s^3*u^2 + (b⁻¹)^3*(s⁻¹)^2*b^4*s^3*u/2 -
    (b⁻¹)^3*(s⁻¹)^2*b^4*s^3 + (b⁻¹)^3*(s⁻¹)^2*b^4*s^2*u^2 - (b⁻¹)^3*(s⁻¹)^2*b^4*s^2*u/4 -
    (b⁻¹)^3*(s⁻¹)*b^4*s^3*u/4 + (b⁻¹)^3*(s⁻¹)*b^4*s^3 - (b⁻¹)^3*(s⁻¹)*b^4*s^2*u^2 +
    (b⁻¹)^3*(s⁻¹)*b^4*s^2*u/2 - (b⁻¹)^3*(s⁻¹)*b^4*s^2 + (b⁻¹)^3*(s⁻¹)*b^4*s*u^2 - (b⁻¹)^3*(s⁻¹)*b^4*s*u/4
    - (b⁻¹)^3*b^4*s^2*u/4 + (b⁻¹)^3*b^4*s^2 - (b⁻¹)^3*b^4*s*u^2 + (b⁻¹)^3*b^4*s*u/2 - (b⁻¹)^3*b^4*s +
    (b⁻¹)^3*b^4*u^2 - (b⁻¹)^3*b^4*u/4 - (b⁻¹)^2*(s⁻¹)^3*b^4*s^3*u^2/4 + 5*(b⁻¹)^2*(s⁻¹)^2*b^4*s^3*u^2/2 -
    2*(b⁻¹)^2*(s⁻¹)^2*b^4*s^3*u - (b⁻¹)^2*(s⁻¹)^2*b^4*s^3/4 - (b⁻¹)^2*(s⁻¹)^2*b^4*s^2*u^2/4 -
    (b⁻¹)^2*(s⁻¹)*b^4*s^3*u^2/4 - 2*(b⁻¹)^2*(s⁻¹)*b^4*s^3*u + 5*(b⁻¹)^2*(s⁻¹)*b^4*s^3/2 +
    5*(b⁻¹)^2*(s⁻¹)*b^4*s^2*u^2/2 - 2*(b⁻¹)^2*(s⁻¹)*b^4*s^2*u - (b⁻¹)^2*(s⁻¹)*b^4*s^2/4 -
    (b⁻¹)^2*(s⁻¹)*b^4*s*u^2/4 - (b⁻¹)^2*b^4*s^3/4 - (b⁻¹)^2*b^4*s^2*u^2/4 - 2*(b⁻¹)^2*b^4*s^2*u +
    5*(b⁻¹)^2*b^4*s^2/2 + 5*(b⁻¹)^2*b^4*s*u^2/2 - 2*(b⁻¹)^2*b^4*s*u - (b⁻¹)^2*b^4*s/4 - (b⁻¹)^2*b^4*u^2/4
    - (b⁻¹)*(s⁻¹)^2*b^4*s^3*u^2 - (b⁻¹)*(s⁻¹)^2*b^4*s^3*u/4 + (b⁻¹)*(s⁻¹)*b^4*s^3*u^2 +
    (b⁻¹)*(s⁻¹)*b^4*s^3*u/2 + (b⁻¹)*(s⁻¹)*b^4*s^3 - (b⁻¹)*(s⁻¹)*b^4*s^2*u^2 - (b⁻¹)*(s⁻¹)*b^4*s^2*u/4 -
    (b⁻¹)*b^4*s^3*u/4 - (b⁻¹)*b^4*s^3 + (b⁻¹)*b^4*s^2*u^2 + (b⁻¹)*b^4*s^2*u/2 + (b⁻¹)*b^4*s^2 -
    (b⁻¹)*b^4*s*u^2 - (b⁻¹)*b^4*s*u/4 - (s⁻¹)*b^4*s^3*u^2 + (s⁻¹)*b^4*s^3*u + b^4*s^3*u - b^4*s^3 -
    b^4*s^2*u^2 + b^4*s^2*u) * (mul_inv_cancel₀ hs) + ((b⁻¹)^3*b^3*s*u - (b⁻¹)^3*b^3*s - (b⁻¹)^3*b^3*u^2 +
    (b⁻¹)^3*b^3*u - (b⁻¹)^2*b^3*s^2*u/4 + (b⁻¹)^2*b^3*s^2 - (b⁻¹)^2*b^3*s*u^2 + (b⁻¹)^2*b^3*s*u/2 -
    (b⁻¹)^2*b^3*s + (b⁻¹)^2*b^3*u^2 - (b⁻¹)^2*b^3*u/4 + (b⁻¹)^2*b^2*s*u - (b⁻¹)^2*b^2*s - (b⁻¹)^2*b^2*u^2
    + (b⁻¹)^2*b^2*u - (b⁻¹)*b^3*s^3/4 - (b⁻¹)*b^3*s^2*u^2/4 - 2*(b⁻¹)*b^3*s^2*u + 5*(b⁻¹)*b^3*s^2/2 +
    5*(b⁻¹)*b^3*s*u^2/2 - 2*(b⁻¹)*b^3*s*u - (b⁻¹)*b^3*s/4 - (b⁻¹)*b^3*u^2/4 - (b⁻¹)*b^2*s^2*u/4 +
    (b⁻¹)*b^2*s^2 - (b⁻¹)*b^2*s*u^2 + (b⁻¹)*b^2*s*u/2 - (b⁻¹)*b^2*s + (b⁻¹)*b^2*u^2 - (b⁻¹)*b^2*u/4 +
    (b⁻¹)*b*s*u - (b⁻¹)*b*s - (b⁻¹)*b*u^2 + (b⁻¹)*b*u - b^3*s^3*u/4 - b^3*s^3 + b^3*s^2*u^2 + b^3*s^2*u/2
    + b^3*s^2 - b^3*s*u^2 - b^3*s*u/4 - b^2*s^3/4 - b^2*s^2*u^2/4 - 2*b^2*s^2*u + 5*b^2*s^2/2 +
    5*b^2*s*u^2/2 - 2*b^2*s*u - b^2*s/4 - b^2*u^2/4 - b*s^2*u/4 + b*s^2 - b*s*u^2 + b*s*u/2 - b*s + b*u^2
    - b*u/4 + s*u - s - u^2 + u) * (mul_inv_cancel₀ hb)

theorem exchange_exceptional (u : ℂ) :
    (exceptional s⁻¹ (u/s)).eval b⁻¹ = 0 ↔ (exceptional s u).eval b = 0 := by
  have hgp := congrArg (fun z : ℂ => z = 0) (exchange_gp hs hb u)
  have hgm := congrArg (fun z : ℂ => z = 0) (exchange_gm hs hb u)
  have hcross := congrArg (fun z : ℂ => z = 0) (exchange_cross hs hb u)
  have hD := congrArg (fun z : ℂ => z = 0) (exchange_D hs hb u)
  have hJ := congrArg (fun z : ℂ => z = 0) (exchange_J hs hb u)
  have hL := congrArg (fun z : ℂ => z = 0) (exchange_L hs hb u)
  have hE3 := congrArg (fun z : ℂ => z = 0) (exchange_E3 hs hb u)
  have hE4 := congrArg (fun z : ℂ => z = 0) (exchange_E4 hs hb u)

  simp [mul_eq_zero,hs,hb] at hgp hgm hcross hD hJ hL hE3 hE4
  simp only [exceptional,reduced,common,eval_mul,mul_eq_zero,hgp,hgm,hcross,hD,hJ,hL,hE3,hE4]

end
end Ericksen.AppendixJ.Third
