import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce17
import AppendixJ.UnmixLinear17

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

def B2_17 (h s : ℂ) (z : V) : ℂ :=
      ((((h+s-1)/(s)*z 0*z 5 +
      (h+s-1)/(s)*z 2*z 12) +
      ((-3*h)/(2)*z 3*z 16 +
      (h-1)/(s)*z 4*z 12)) +
      (((-h-s+1)/(s)*z 5*z 8 +
      (2*h^(2:ℕ)+h*s-3*h+s+1)/(s)*z 5*z 13) +
      (-2*z 10*z 12 +
      -3*z 12*z 14)))

theorem readB2_17 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 17) =
      B2_17 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR17 spec e,R17,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL17 spec (h := h)]
  simp only [L17,
    dir_b,dir_q,dir_t]
  simp only [motion2 spec e]
  simp [B2_17,rate,velocity2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
