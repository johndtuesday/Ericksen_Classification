import AppendixJ.BalanceSpectrum
import AppendixJ.PolarVector

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

/-- The common multiplier in the two cleared cubic readings. -/
def kappa (s u a : ℂ) :=
  -144*(u-1)^2*(s-u)*(Angle.gp s u).eval (a^2)*(Angle.alt s u).eval (a^2)*
    (Angle.J s u).eval (a^2)

theorem last_factor (s u a : ℂ) :
    Polar.proposed s u a 5 =
    18*a*(u-1)*(s-u)*(Angle.gm s u).eval (a^2)*(Angle.alt s u).eval (a^2)*
      (Angle.J s u).eval (a^2) := by
  change Polar.candidate192 s u a = _
  simp only [Polar.candidate192,Angle.gm,Angle.eval_step,Angle.alt,Polynomial.eval_C,
    Angle.J,Angle.H]
  ring

variable {s u m p a : ℂ}
theorem gain_identity (c : Spectrum s u m p) (h : Domain m p a) :
    Polar.proposed s u a 5 * factor m p a * (Angle.gp s u).eval (a^2) =
      -u * kappa s u a := by
  have n : (Angle.gm s u).eval (a^2) ≠ 0 := by
    rw [c.gm]
    exact mul_ne_zero c.distinct h.minus
  rw [last_factor,c.amp h]
  unfold kappa
  field_simp [n,h.ha]
  ring

/-- The two cubic coefficients after division by the conic. Only
the identity coupling the angular polynomials L and R is needed. -/
theorem finish (a d l r b f g k u t y x : ℂ) (hd : d ≠ 0) (hu : u ≠ 0)
    (ha : a ≠ 0) (rel : x*d-6*r = -3*l) (scale : b*f*g = -u*k) :
    let off := f*(3*r)/d
    let h := f*(t*g)*x/(3*d)
    a^2*d^2 * (b*(h - 2*t*g/(3*d)*off)) = k*(u*t*a^2*l) ∧
    a^2*d^2 * (b*(-(y*g/(3*u*a^2*d))*off)) = k*(y*r) := by
  dsimp only
  constructor
  · field_simp (config := {maxDischargeDepth := 30}) [hd]
    linear_combination 3*d^3*b*f*g*t*a^2*rel - 9*d^3*t*a^2*l*scale
  · field_simp (config := {maxDischargeDepth := 30}) [ha,hu,hd]
    linear_combination -3*a^2*d^2*y*r*scale

end
end Ericksen.AppendixJ.Balance
