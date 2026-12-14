import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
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

def B1_17 (h s : ℂ) (z : V) : ℂ :=
      (((z 0*z 14 +
      ((-h)/(2)*z 0*z 16 +
      (-h-s+1)/(s)*z 2*z 8)) +
      (((h^(2:ℕ)+h*s-h)/(2*s)*z 2*z 13 +
      (1-h)/(s)*z 4*z 8) +
      ((h^(2:ℕ)-h)/(2*s)*z 4*z 13 +
      (2*h^(2:ℕ)+2*h*s-2*h+2*s)/(s*(h-1))*z 5*z 7))) +
      ((((2*h^(2:ℕ)+2*h*s-2*h+2*s)/(s*(h-1))*z 5*z 11 +
      (3*h-3)/(s)*z 5*z 12) +
      ((-3*h)/(2)*z 6*z 13 +
      z 8*z 10)) +
      ((3*z 8*z 14 +
      (-h)/(2)*z 8*z 16) +
      (-2*h*z 10*z 13 +
      -h*z 13*z 14))))

theorem readB1_17 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 17) =
      B1_17 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR17 spec e,R17,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL17 spec (h := h)]
  simp only [L17,
    dir_b,dir_q,dir_t]
  simp only [motion1 spec e]
  simp [B1_17,rate,velocity1]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
