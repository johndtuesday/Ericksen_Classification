import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce14
import AppendixJ.UnmixLinear14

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

def B1_14 (h s : ℂ) (z : V) : ℂ :=
      (((z 0*z 12 +
      (1-h)/(s)*z 4*z 5) +
      (z 5*z 10 +
      (3*z 5*z 14 +
      (-3*h)/(2)*z 5*z 16))) +
      (((2*s)/((h-1)^(2:ℕ))*z 7*z 8 +
      (-h*z 7*z 13 +
      (2*s)/((h-1)^(2:ℕ))*z 8*z 11)) +
      (3*z 8*z 12 +
      (-h*z 11*z 13 +
      (-3*h)/(2)*z 12*z 13))))

theorem readB1_14 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 14) =
      B1_14 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR14 spec e,R14,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL14 spec (h := h)]
  simp only [L14,
    dir_b,dir_q,dir_t]
  simp only [motion1 spec e]
  simp [B1_14,rate,velocity1]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
