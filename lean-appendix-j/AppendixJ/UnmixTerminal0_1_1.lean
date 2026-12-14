import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd1_1
import AppendixJ.UnmixEndLinear1_1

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

def Dt0_1_1 (h s : ℂ) (z : V) : ℂ :=
      (((-8*z 0*z 16 +
      ((-8*h-8*s+8)/(h*s)*z 2*z 8 +
      (4*h+4*s-4)/(s)*z 2*z 13)) +
      (((8*h^(2:ℕ)+8*h*s-8*h+8*s)/(h*s*(h-1))*z 5*z 7 +
      (8*h^(2:ℕ)+8*h*s-8*h+8*s)/(h*s*(h-1))*z 5*z 11) +
      ((-8*h-8*s+8)/(s)*z 6*z 8 +
      (4*h^(2:ℕ)+4*h*s-4*h+30*s)/(s)*z 6*z 13))) +
      (((-8*h-8*s+8)/(s)*z 8*z 10 +
      (6*z 8*z 16 +
      -2*z 9*z 16)) +
      (((4*h^(2:ℕ)+4*h*s-4*h-24*s)/(s)*z 10*z 13 +
      8*z 13*z 14) +
      (-6*z 13*z 15 +
      (-5*h)/(2)*z 13*z 16))))

theorem readDt0_1_1 (z : V) :
    quad 0 z (spatial (metric s u) 0 (lastField (metric s u) bx qx tx 1 1)) =
      Dt0_1_1 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT1_1 spec e,T1_1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL1_1 spec (h := h)]
  simp only [TL1_1,
    dir_b,dir_q,dir_t]
  simp only [motion0 spec e]
  simp [Dt0_1_1,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
