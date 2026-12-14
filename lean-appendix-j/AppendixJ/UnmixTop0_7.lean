import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce7
import AppendixJ.UnmixLinear7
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

def B0_7 (h s : ℂ) (z : V) : ℂ :=
      ((((15*z 0*z 3 +
      -z 0*z 7) +
      (14*z 0*z 11 +
      (3*z 0*z 12 +
      -12*z 1*z 6))) +
      ((12*z 1*z 10 +
      (-6*z 1*z 14 +
      2*z 1*z 15)) +
      ((h)/(2)*z 1*z 16 +
      ((2*h+2*s-2)/(s)*z 2*z 5 +
      -8*z 3*z 8)))) +
      (((9*z 3*z 9 +
      2*h*z 3*z 13) +
      ((4*h-4)/(s)*z 4*z 5 +
      ((2*h*s+2*h-2*s-2)/(s)*z 5*z 6 +
      (2*h*s+2*h+5*s-2)/(s)*z 5*z 10))) +
      ((-z 5*z 14 +
      (z 5*z 15 +
      -3*z 7*z 9)) +
      (-9*z 8*z 11 +
      (4*z 9*z 11 +
      z 9*z 12)))))

theorem readB0_7 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 7) =
      B0_7 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR7 spec e,R7,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL7 spec e]
  simp only [L7,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_6 spec e,
    readE0_1 spec e,readE0_5 spec e,
    motion0 spec e]
  simp [B0_7,rate,velocity0,
    Y0_6,
    E0_1,E0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
