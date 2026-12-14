import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce6
import AppendixJ.UnmixLinear6
import AppendixJ.UnmixBrackets2
import AppendixJ.UnmixRestore2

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

def B2_6 (h s : ℂ) (z : V) : ℂ :=
      (((((-2*h-2*s+2)/((h-1)^(2:ℕ))*z 0*z 8 +
      (4*z 0*z 13 +
      (-12*h-12*s+12)/(s*(h-1))*z 1*z 5)) +
      (((2*h^(3:ℕ)+2*h^(2:ℕ)*s-6*h^(2:ℕ)-5*h*s+6*h-s^(2:ℕ)+3*s-2)/(2*h*s*(h-1)^(2:ℕ))*z 2*z 2 +
      (2*h+2*s-2)/(s*(h-1))*z 2*z 4) +
      ((h+s-1)/((h-1)^(2:ℕ))*z 2*z 6 +
      -z 2*z 16))) +
      ((((2)/(h-1)*z 3*z 3 +
      (16)/(h-1)*z 3*z 7) +
      ((12)/(h-1)*z 3*z 11 +
      (2)/(h-1)*z 3*z 12)) +
      (((2*h^(2:ℕ)+2*h*s-2*h-5*s)/(2*s*(h-1)^(2:ℕ))*z 4*z 4 +
      (-1)/(h-1)*z 4*z 6) +
      ((24)/(h-1)*z 4*z 10 +
      (-16)/(h-1)*z 4*z 14)))) +
      (((((2)/(h-1)*z 4*z 15 +
      (h)/(h-1)*z 4*z 16) +
      ((2*h+2*s-2)/(s*(h-1))*z 5*z 5 +
      (54*h^(2:ℕ)-h*s-109*h+55)/(2*(h-1)^(2:ℕ))*z 6*z 6)) +
      ((4*z 6*z 14 +
      -4*z 6*z 15) +
      (-2*h*z 6*z 16 +
      (4)/(h-1)*z 7*z 7))) +
      ((((8)/(h-1)*z 7*z 11 +
      (-4)/(h-1)*z 7*z 12) +
      (-4*z 8*z 13 +
      -2*z 9*z 13)) +
      ((-4*z 10*z 10 +
      (-8)/(h-1)*z 11*z 11) +
      ((-2)/(h-1)*z 11*z 12 +
      -h*z 13*z 13)))))

theorem readB2_6 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 6) =
      B2_6 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR6 spec e,R6,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL6 spec e]
  simp only [L6,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY2_3 spec e,readY2_7 spec e,
    readE2_2 spec e,
    motion2 spec e]
  simp [B2_6,rate,velocity2,
    Y2_3,Y2_7,
    E2_2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
