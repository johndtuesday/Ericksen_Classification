import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd0_1
import AppendixJ.UnmixEndLinear0_1
import AppendixJ.UnmixEnd1_1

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

def Dt1_0_1 (h s : ℂ) (z : V) : ℂ :=
      (((-4*z 0*z 16 +
      ((-4*h-4*s+4)/(h*s)*z 2*z 8 +
      (2*h+2*s-2)/(s)*z 2*z 13)) +
      (((12)/(h*(h-1))*z 5*z 7 +
      (12)/(h*(h-1))*z 5*z 11) +
      (12*z 6*z 13 +
      (4*s)/(h*(h-1)^(2:ℕ))*z 8*z 10))) +
      ((((-4*s)/(h*(h-1)^(2:ℕ))*z 8*z 14 +
      (-4*s)/(h*(h-1)^(2:ℕ))*z 8*z 15) +
      (2*z 8*z 16 +
      2*z 9*z 16)) +
      ((-14*z 10*z 13 +
      5*z 13*z 14) +
      (2*z 13*z 15 +
      (h)/(2)*z 13*z 16))))

theorem readDt1_0_1 (z : V) :
    quad 0 z (spatial (metric s u) 1 (lastField (metric s u) bx qx tx 0 1)) =
      Dt1_0_1 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT0_1 spec e,T0_1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL0_1 spec (h := h)]
  simp only [TL0_1,
    show (X (16 : Fin 17) : P) = tx 1 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readT1_1 spec e,
    motion1 spec e]
  simp [Dt1_0_1,rate,velocity1,
    T1_1]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
