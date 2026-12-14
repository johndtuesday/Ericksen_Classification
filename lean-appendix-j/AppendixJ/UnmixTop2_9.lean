import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce9
import AppendixJ.UnmixLinear9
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

def B2_9 (h s : ℂ) (z : V) : ℂ :=
      (((((-2*h-2*s+2)/(s)*z 0*z 5 +
      ((3*h+3*s-3)/(s)*z 1*z 8 +
      (-h^(2:ℕ)-h*s+h+4*s)/(s)*z 1*z 13)) +
      ((h+s-1)/(s)*z 2*z 3 +
      ((h+s-1)/(s)*z 2*z 7 +
      (h+s-1)/(s)*z 2*z 11))) +
      (((2)/(h)*z 2*z 12 +
      ((-h^(2:ℕ)-h*s+h+4*s)/(s)*z 3*z 6 +
      2*z 3*z 10)) +
      (2*z 3*z 14 +
      (-z 3*z 15 +
      (-3*h)/(2)*z 3*z 16)))) +
      ((((h^(2:ℕ)+h*s-h)/(s*(h-1))*z 4*z 7 +
      ((h^(2:ℕ)+h*s-h)/(s*(h-1))*z 4*z 11 +
      (3*h+3*s-3)/(s)*z 5*z 8)) +
      ((-h-s+1)/(s)*z 5*z 9 +
      ((h^(2:ℕ)+h*s-h+4*s)/(2*s)*z 5*z 13 +
      8*z 6*z 7))) +
      ((6*z 6*z 11 +
      (6*z 7*z 10 +
      -5*z 7*z 14)) +
      ((-4*z 10*z 11 +
      -3*z 10*z 12) +
      (2*z 11*z 14 +
      -2*z 12*z 14)))))

theorem readB2_9 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 9) =
      B2_9 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR9 spec e,R9,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL9 spec (h := h)]
  simp only [L9,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE2_1 spec e,readE2_5 spec e,
    motion2 spec e]
  simp [B2_9,rate,velocity2,
    E2_1,E2_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
