import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce1
import AppendixJ.UnmixLinear1
import AppendixJ.UnmixBrackets1
import AppendixJ.UnmixRestore1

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

def B1_1 (h s : ℂ) (z : V) : ℂ :=
      (((((10*z 0*z 0 +
      -12*z 0*z 8) +
      (13*z 0*z 9 +
      3*h*z 0*z 13)) +
      (((9*h-9)/(s)*z 1*z 5 +
      (-3*h^(2:ℕ)+6*h-21*s-3)/(4*h*s)*z 2*z 2) +
      ((3-3*h)/(2*s)*z 2*z 4 +
      (21)/(2)*z 2*z 6))) +
      (((15*z 2*z 10 +
      -9*z 2*z 14) +
      (-4*z 2*z 15 +
      (3-3*h)/(h+s-1)*z 3*z 3)) +
      (((5-5*h)/(h+s-1)*z 3*z 7 +
      (3-3*h)/(h+s-1)*z 3*z 11) +
      ((h-1)/(h+s-1)*z 3*z 12 +
      ((-3*h^(2:ℕ)-3*h*s+3*h+4*s)/(4*s*(h+s-1))*z 4*z 4 +
      (5-5*h)/(h+s-1)*z 4*z 6))))) +
      (((((-2*h+s+3)/(h+s-1)*z 4*z 10 +
      (-h-s)/(h+s-1)*z 4*z 14) +
      ((-h-s)/(h+s-1)*z 4*z 15 +
      (3-3*h)/(s)*z 5*z 5)) +
      (((3*h^(2:ℕ)-13*h*s-19*h+8*s+16)/(4*(h+s-1))*z 6*z 6 +
      (-3*h^(2:ℕ)-6*h*s+5*s+3)/(h+s-1)*z 6*z 10) +
      ((-3*s)/(h+s-1)*z 6*z 14 +
      ((-s)/(h+s-1)*z 6*z 15 +
      (-12*h^(2:ℕ)-12*h*s+12*h-2*s)/((h-1)*(h+s-1))*z 7*z 7)))) +
      ((((-17*h^(2:ℕ)-20*h*s+14*h-4*s+3)/((h-1)*(h+s-1))*z 7*z 11 +
      (3*h-3)/(h+s-1)*z 7*z 12) +
      (-6*z 8*z 8 +
      -3*z 8*z 9)) +
      ((3*h*z 8*z 13 +
      -3*z 9*z 9) +
      ((2*s)/(h+s-1)*z 10*z 10 +
      ((-2*s)/(h+s-1)*z 10*z 14 +
      (-8*h^(2:ℕ)-8*h*s+8*h-2*s)/((h-1)*(h+s-1))*z 11*z 11))))))

theorem readB1_1 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 1) =
      B1_1 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR1 spec e,R1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL1 spec e]
  simp only [L1,
    show (X (0 : Fin 17) : P) = bx 0 by rfl,
    show (X (9 : Fin 17) : P) = qx 0 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY1_0 spec e,
    readE1_0 spec e,
    motion1 spec e]
  simp [B1_1,rate,velocity1,
    Y1_0,
    E1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
