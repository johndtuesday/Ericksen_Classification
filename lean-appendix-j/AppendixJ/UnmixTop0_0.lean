import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce0
import AppendixJ.UnmixLinear0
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

def B0_0 (h s : ℂ) (z : V) : ℂ :=
      (((((-20*z 0*z 0 +
      18*z 0*z 8) +
      (-31*z 0*z 9 +
      -9*h*z 0*z 13)) +
      (((6-6*h)/(s)*z 1*z 5 +
      (2*h^(2:ℕ)-4*h+7*s+2)/(4*h*s)*z 2*z 2) +
      ((h-1)/(s)*z 2*z 4 +
      ((-7)/(2)*z 2*z 6 +
      4*z 2*z 14)))) +
      (((-4*z 2*z 15 +
      -2*h*z 2*z 16) +
      ((2*h-2)/(h+s-1)*z 3*z 3 +
      (-h^(2:ℕ)-4*h*s-2*h+3)/((h-1)*(h+s-1))*z 3*z 7)) +
      (((-4*h*s-4*h+4)/((h-1)*(h+s-1))*z 3*z 11 +
      (3*h-3)/(h+s-1)*z 3*z 12) +
      ((2*h^(2:ℕ)+2*h*s-2*h-5*s)/(4*s*(h+s-1))*z 4*z 4 +
      ((17*h-17)/(2*(h+s-1))*z 4*z 6 +
      (5*h-5)/(h+s-1)*z 4*z 10))))) +
      (((((1-h)/(h+s-1)*z 4*z 14 +
      (h-1)/(h+s-1)*z 4*z 15) +
      ((h^(2:ℕ)-h)/(2*(h+s-1))*z 4*z 16 +
      (-50*h^(2:ℕ)-13*h*s+87*h-37)/(4*(h+s-1))*z 6*z 6)) +
      (((-25*h^(2:ℕ)-16*h*s+34*h-9)/(h+s-1)*z 6*z 10 +
      (h^(2:ℕ)-2*h+1)/(h+s-1)*z 6*z 14) +
      ((-h^(2:ℕ)+2*h-1)/(h+s-1)*z 6*z 15 +
      ((-h^(3:ℕ)+2*h^(2:ℕ)-h)/(2*(h+s-1))*z 6*z 16 +
      (-2*h)/(h-1)*z 7*z 11)))) +
      ((((-2*h*s-2*h+2)/((h-1)*(h+s-1))*z 7*z 12 +
      -2*z 8*z 8) +
      (12*z 8*z 9 +
      (5*h*z 8*z 13 +
      -5*z 9*z 9))) +
      ((-4*h*z 9*z 13 +
      (-10*h^(2:ℕ)-8*h*s+12*h-2)/(h+s-1)*z 10*z 10) +
      ((-2*h*s-2*h+2)/((h-1)*(h+s-1))*z 11*z 11 +
      ((-2*h*s-2*h+2)/((h-1)*(h+s-1))*z 11*z 12 +
      (-5*h^(2:ℕ))/(4)*z 13*z 13))))))

theorem readB0_0 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 0) =
      B0_0 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR0 spec e,R0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL0 spec e]
  simp only [L0,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_5 spec e,
    motion0 spec e]
  simp [B0_0,rate,velocity0,
    Y0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
