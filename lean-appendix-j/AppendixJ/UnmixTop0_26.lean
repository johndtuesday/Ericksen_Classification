import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce26
import AppendixJ.UnmixLinear26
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

def B0_26 (h s : ℂ) (z : V) : ℂ :=
      (((z 0*z 14 +
      ((2*h-2)/(s)*z 1*z 12 +
      (-h^(2:ℕ)+2*h+s-1)/(2*s)*z 2*z 13)) +
      ((1-h)/(s)*z 4*z 8 +
      ((h-1)/(s)*z 5*z 7 +
      (h-1)/(s)*z 5*z 11))) +
      (((3*h-3)/(s)*z 5*z 12 +
      ((-13*h)/(2)*z 6*z 13 +
      z 8*z 10)) +
      ((-3*h)/(2)*z 8*z 16 +
      (h*z 10*z 13 +
      (-3*h)/(2)*z 13*z 14))))

theorem readB0_26 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 26) =
      B0_26 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR26 spec e,R26,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL26 spec e]
  simp only [L26,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE0_3 spec e,
    motion0 spec e]
  simp [B0_26,rate,velocity0,
    E0_3]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
