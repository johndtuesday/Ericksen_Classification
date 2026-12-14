import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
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

def B0_17 (h s : ℂ) (z : V) : ℂ :=
      (((-2*z 0*z 12 +
      ((h+s-1)/(s)*z 2*z 5 +
      (-9*h)/(2)*z 3*z 13)) +
      ((3*h-3)/(s)*z 4*z 5 +
      ((2*h*s+2*h-2)/(s)*z 5*z 6 +
      (2*h*s+2*h-2*s-2)/(s)*z 5*z 10))) +
      ((z 5*z 14 +
      (-z 5*z 15 +
      (-3*h)/(2)*z 5*z 16)) +
      ((z 8*z 12 +
      -z 9*z 12) +
      ((-3*h)/(2)*z 11*z 13 +
      (-5*h)/(2)*z 12*z 13))))

theorem readB0_17 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 17) =
      B0_17 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR17 spec e,R17,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL17 spec (h := h)]
  simp only [L17,
    dir_b,dir_q,dir_t]
  simp only [motion0 spec e]
  simp [B0_17,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
