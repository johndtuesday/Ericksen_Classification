import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce9
import AppendixJ.UnmixLinear9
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

def B1_9 (h s : ℂ) (z : V) : ℂ :=
      ((((6*z 0*z 10 +
      (z 0*z 14 +
      -2*z 0*z 15)) +
      ((-h)/(2)*z 0*z 16 +
      ((12)/(h-1)*z 1*z 7 +
      (8)/(h-1)*z 1*z 11))) +
      (((2-2*h)/(s)*z 1*z 12 +
      ((h^(2:ℕ)-2*h-3*s+1)/(2*s)*z 2*z 13 +
      (2-2*h)/(s)*z 3*z 5)) +
      ((-4)/(h-1)*z 4*z 9 +
      ((h^(2:ℕ)-h)/(2*s)*z 4*z 13 +
      (1-h)/(s)*z 5*z 7)))) +
      ((((-2*h^(2:ℕ)+4*h+4*s-2)/(s*(h-1))*z 5*z 11 +
      ((2*h-2)/(s)*z 5*z 12 +
      z 6*z 9)) +
      ((h)/(2)*z 6*z 13 +
      (z 8*z 10 +
      5*z 8*z 14))) +
      ((z 8*z 15 +
      ((-h)/(2)*z 8*z 16 +
      -3*z 9*z 10)) +
      (z 9*z 14 +
      ((-5*h)/(2)*z 10*z 13 +
      (-h)/(2)*z 13*z 14)))))

theorem readB1_9 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 9) =
      B1_9 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR9 spec e,R9,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL9 spec (h := h)]
  simp only [L9,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE1_1 spec e,readE1_5 spec e,
    motion1 spec e]
  simp [B1_9,rate,velocity1,
    E1_1,E1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
