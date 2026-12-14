import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce8
import AppendixJ.UnmixLinear8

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

def B0_8 (h _s : ℂ) (z : V) : ℂ :=
      ((((-4*h*z 0*z 13 +
      -h*z 2*z 16) +
      ((-2*h)/(h-1)*z 3*z 7 +
      (-2*h)/(h-1)*z 3*z 11)) +
      ((-8*h*z 6*z 10 +
      -2*h*z 6*z 14) +
      (-2*h*z 6*z 15 +
      -h^(2:ℕ)*z 6*z 16))) +
      ((((-2*h)/(h-1)*z 7*z 7 +
      (-2*h)/(h-1)*z 7*z 11) +
      ((-2*h)/(h-1)*z 7*z 12 +
      2*h*z 8*z 13)) +
      ((-h*z 9*z 13 +
      -4*h*z 10*z 14) +
      ((-2*h)/(h-1)*z 11*z 12 +
      (-h^(2:ℕ))/(4)*z 13*z 13))))

theorem readB0_8 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) =
      B0_8 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR8 spec e,R8,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL8 spec (h := h)]
  simp only [L8,
    dir_b,dir_q,dir_t]
  simp only [motion0 spec e]
  simp [B0_8,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
