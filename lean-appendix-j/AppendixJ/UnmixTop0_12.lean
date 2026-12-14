import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce12
import AppendixJ.UnmixLinear12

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

def B0_12 (h s : ℂ) (z : V) : ℂ :=
      (((((4*h+4*s-4)/(h-1)*z 0*z 8 +
      ((-3*h^(2:ℕ)+5*h*s+11*h-8)/(2*(h-1))*z 0*z 13 +
      (-h-s+1)/(4*h*(h-1))*z 2*z 2)) +
      (((h+s-1)/(2*(h-1))*z 2*z 6 +
      (h+s-1)/(h-1)*z 2*z 10) +
      ((-h-s+1)/(h-1)*z 2*z 14 +
      (h+s-1)/(h-1)*z 2*z 15))) +
      ((((h^(2:ℕ)+h*s-h)/(2*(h-1))*z 2*z 16 +
      -10*z 3*z 3) +
      (-16*z 3*z 11 +
      -9*z 3*z 12)) +
      (((45)/(4*(h-1))*z 4*z 4 +
      (-73)/(2)*z 4*z 6) +
      (-29*z 4*z 10 +
      5*z 4*z 14)))) +
      ((((-5*z 4*z 15 +
      (-5*h)/(2)*z 4*z 16) +
      ((48*h^(2:ℕ)-h*s-97*h+49)/(4*(h-1))*z 6*z 6 +
      (24*h^(2:ℕ)-h*s-49*h+25)/(h-1)*z 6*z 10)) +
      (((h*s+h-1)/(h-1)*z 6*z 14 +
      (-h*s-h+1)/(h-1)*z 6*z 15) +
      ((-h^(2:ℕ)*s-h^(2:ℕ)+h)/(2*(h-1))*z 6*z 16 +
      (-2*h-2*s+2)/(h-1)*z 8*z 8))) +
      ((((4*h+4*s-4)/(h-1)*z 8*z 9 +
      (h-1)*z 8*z 13) +
      ((h*s+h-1)/(h-1)*z 9*z 13 +
      (12*h^(2:ℕ)+2*h*s-22*h+10)/(h-1)*z 10*z 10)) +
      ((-4*z 11*z 11 +
      -9*z 11*z 12) +
      (-5*z 12*z 12 +
      (h^(2:ℕ)*s+h^(2:ℕ)-h)/(2*(h-1))*z 13*z 13)))))

theorem readB0_12 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 12) =
      B0_12 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR12 spec e,R12,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL12 spec (h := h)]
  simp only [L12,
    dir_b,dir_q,dir_t]
  simp only [motion0 spec e]
  simp [B0_12,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
