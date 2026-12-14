import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce11
import AppendixJ.UnmixLinear11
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

def B1_11 (h s : ℂ) (z : V) : ℂ :=
      ((((4*h*z 0*z 13 +
      12*z 2*z 14) +
      (-2*h*z 2*z 16 +
      ((12*h)/(h-1)*z 3*z 7 +
      (12*h)/(h-1)*z 3*z 11))) +
      (((2*h^(2:ℕ)-2*h)/(s)*z 3*z 12 +
      ((2*h)/(h-1)*z 4*z 10 +
      (-2*h)/(h-1)*z 4*z 14)) +
      ((-2*h)/(h-1)*z 4*z 15 +
      (-4*h*z 6*z 6 +
      2*h*z 6*z 10)))) +
      (((-6*h*z 6*z 14 +
      -2*h*z 6*z 15) +
      ((8*h)/(h-1)*z 7*z 7 +
      ((4*h)/(h-1)*z 7*z 11 +
      (-8*h)/(h-1)*z 7*z 12))) +
      ((-2*h*z 8*z 13 +
      (-2*h*z 9*z 13 +
      -4*h*z 10*z 10)) +
      (-6*h*z 10*z 14 +
      ((-4*h)/(h-1)*z 11*z 11 +
      (-8*h)/(h-1)*z 11*z 12)))))

theorem readB1_11 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 11) =
      B1_11 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR11 spec e,R11,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL11 spec e]
  simp only [L11,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE1_4 spec e,
    motion1 spec e]
  simp [B1_11,rate,velocity1,
    E1_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
