import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce16
import AppendixJ.UnmixLinear16
import AppendixJ.UnmixBrackets0

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def B0_16 (h s : ℂ) (z : V) : ℂ :=
      (((((-h-s+1)/(h-1)*z 0*z 8 +
      ((4*h-4)*z 0*z 13 +
      (-6*h-6*s+6)/(s)*z 1*z 5)) +
      ((2*h^(3:ℕ)+2*h^(2:ℕ)*s-6*h^(2:ℕ)-5*h*s+6*h-s^(2:ℕ)+3*s-2)/(4*h*s*(h-1))*z 2*z 2 +
      ((h+s-1)/(s)*z 2*z 4 +
      (h+s-1)/(2*(h-1))*z 2*z 6))) +
      ((6*z 3*z 7 +
      (2*z 3*z 11 +
      z 3*z 12)) +
      (((2*h^(2:ℕ)+2*h*s-2*h-5*s)/(4*s*(h-1))*z 4*z 4 +
      (-3)/(2)*z 4*z 6) +
      (13*z 4*z 10 +
      -7*z 4*z 14)))) +
      (((3*z 4*z 15 +
      ((h)/(2)*z 4*z 16 +
      (78*h^(2:ℕ)-h*s-157*h+79)/(4*(h-1))*z 6*z 6)) +
      (((1-h)*z 6*z 10 +
      (3*h-3)*z 6*z 14) +
      ((h-1)*z 6*z 15 +
      (h^(2:ℕ)-h)/(2)*z 6*z 16))) +
      ((6*z 7*z 11 +
      (2*z 7*z 12 +
      (3-3*h)*z 8*z 13)) +
      (((h-1)*z 9*z 13 +
      (6-6*h)*z 10*z 10) +
      ((4*h-4)*z 10*z 14 +
      3*z 11*z 12)))))

theorem readB0_16 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 16) =
      B0_16 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR16 spec e,R16,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL16 spec e]
  simp only [L16,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_5 spec e,
    motion0 spec e]
  simp [B0_16,rate,velocity0,
    Y0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
