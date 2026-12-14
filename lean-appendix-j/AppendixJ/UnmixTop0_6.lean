import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce6
import AppendixJ.UnmixLinear6
import AppendixJ.UnmixBrackets0
import AppendixJ.UnmixRestore0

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

def B0_6 (h _s : ℂ) (z : V) : ℂ :=
      (((((4)/(h-1)*z 0*z 4 +
      -44*z 0*z 6) +
      (-16*z 0*z 10 +
      (4*z 0*z 14 +
      -4*z 0*z 15))) +
      ((-2*h*z 0*z 16 +
      ((-30)/(h-1)*z 1*z 3 +
      (-24)/(h-1)*z 1*z 7)) +
      ((-44)/(h-1)*z 1*z 11 +
      ((-4)/(h-1)*z 1*z 12 +
      -6*z 2*z 13)))) +
      ((((2)/(h-1)*z 3*z 5 +
      ((-4)/(h-1)*z 4*z 8 +
      (2)/(h-1)*z 4*z 9)) +
      ((8*h)/(h-1)*z 4*z 13 +
      ((-14)/(h-1)*z 5*z 11 +
      (2)/(h-1)*z 5*z 12))) +
      ((20*z 6*z 8 +
      (-32*z 6*z 9 +
      -14*h*z 6*z 13)) +
      (4*z 8*z 10 +
      (-8*z 9*z 10 +
      -6*h*z 10*z 13)))))

theorem readB0_6 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 6) =
      B0_6 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR6 spec e,R6,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL6 spec e]
  simp only [L6,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_3 spec e,readY0_7 spec e,
    readE0_2 spec e,
    motion0 spec e]
  simp [B0_6,rate,velocity0,
    Y0_3,Y0_7,
    E0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
