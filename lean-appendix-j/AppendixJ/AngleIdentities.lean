import AppendixJ.AngleFactors

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000

variable (s u b : ℂ)

def A := s*b^2-1
def W := (s-1)^2*u*b

theorem eval_step (p : ℂ[X]) (c : ℂ) :
    (step p c).eval b = p.eval b * b + c := by simp [step]

theorem rank_identity :
    (gm s u).eval b * (tilt s u).eval b + 2 * H s u * A s b = 3 * (D s u).eval b := by
  simp only [D,gm,tilt,A,H,eval_step,eval_C]
  ring

theorem cubic_identity :
    3*(D s u).eval b*(gm s u).eval b - W s u b*(gp s u).eval b =
      3*H s u*(E3 s u).eval b := by
  simp only [D,gm,gp,H,W,E3,eval_step,eval_C]
  ring

/-- This gives the intersection of the two exceptional divisors directly. -/
theorem quartic_identity :
    4*(E4 s u).eval b = H s u*(A s b)^2 + 3*(tilt s u).eval b*(E3 s u).eval b := by
  simp only [E4,H,A,tilt,E3,eval_step,eval_C]
  ring

theorem denominator_identity :
    3*(L s u).eval b = A s b*(D s u).eval b + 2*(tilt s u).eval b*(E3 s u).eval b := by
  simp only [L,D,H,A,tilt,E3,eval_step,eval_C]
  ring

theorem parameter_identity :
    3*(E3 s u).eval b =
    u*(s*b+1)*(3*s*b^2-s*b+b-3)-s*(b+1)*(3*s*b^2+s*b-b-3) := by
  simp only [E3,eval_step,eval_C]
  ring

/-- R is the quotient of the cubic numerator by G₋. -/
def R := (L s u).eval b - (tilt s u).eval b * (E3 s u).eval b / 3
def N := (gm s u).eval b * R s u b

theorem numerator_identity :
    3 * R s u b = A s b*(D s u).eval b + (tilt s u).eval b*(E3 s u).eval b := by
  unfold R
  linear_combination denominator_identity s u b

def conicB := 2*(s-1)*(gp s u).eval b / (3*(D s u).eval b)
def conicC := (gm s u).eval b * (gp s u).eval b / (3*u*b*(D s u).eval b)
def slope := N s u b / (u*(s-1)*b*(L s u).eval b)

theorem discriminant (hu : u ≠ 0) (hb : b ≠ 0) (hd : (D s u).eval b ≠ 0) :
    conicB s u b ^ 2 - 4*conicC s u b =
      -4*H s u*(gp s u).eval b*(E3 s u).eval b / (3*u*b*(D s u).eval b^2) := by
  unfold conicB conicC
  have e := cubic_identity s u b
  unfold W at e
  field_simp (config := {maxDischargeDepth := 20}) [hu,hb,hd]
  linear_combination -36*(gp s u).eval b*u*b*(D s u).eval b^3*e

end
end Ericksen.AppendixJ.Angle
