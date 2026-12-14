import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition37
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential37
import AppendixJ.UnmixBrackets2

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

def Dv2_37 (h s : ℂ) (z : V) : ℂ :=
      (((((-2*h-2*s+2)/(h-1)*z 0*z 14 +
      (-3*h^(2:ℕ)-3*h*s+3*h)/(h-1)*z 0*z 16) +
      ((6*h+6*s-6)/(s)*z 1*z 12 +
      ((2*h^(3:ℕ)+2*h^(2:ℕ)*s-6*h^(2:ℕ)-6*h*s+6*h-2*s^(2:ℕ)+4*s-2)/(h*s*(h-1))*z 2*z 8 +
      (-2*h^(3:ℕ)-2*h^(2:ℕ)*s+6*h^(2:ℕ)+6*h*s-6*h+2*s^(2:ℕ)-4*s+2)/(s*(h-1))*z 2*z 13))) +
      (((12*h+12*s-12)/(s)*z 3*z 5 +
      ((16*h+16*s-16)/(s)*z 4*z 8 +
      (-9*h^(2:ℕ)-9*h*s+9*h)/(s)*z 4*z 13)) +
      ((-4*h-4*s+4)/(s)*z 5*z 7 +
      ((14*h+14*s-14)/(s)*z 5*z 11 +
      (-16*h-16*s+16)/(s)*z 5*z 12)))) +
      ((((-4*h^(3:ℕ)-4*h^(2:ℕ)*s+12*h^(2:ℕ)+10*h*s-12*h+2*s^(2:ℕ)-6*s+4)/(s*(h-1))*z 6*z 8 +
      (2*h^(4:ℕ)+2*h^(3:ℕ)*s-6*h^(3:ℕ)-6*h^(2:ℕ)*s+6*h^(2:ℕ)-2*h*s^(2:ℕ)+4*h*s-2*h)/(s*(h-1))*z 6*z 13) +
      ((-4*h^(2:ℕ)-4*h*s+8*h+4*s-4)/(s)*z 8*z 10 +
      ((4*h+4*s-4)/(h-1)*z 8*z 14 +
      (-4*h-4*s+4)/(h-1)*z 8*z 15))) +
      (((h^(2:ℕ)-2*h-s+1)/(h-1)*z 8*z 16 +
      ((-4*h-4*s+4)/(h-1)*z 9*z 14 +
      (-h^(2:ℕ)-h*s+h)/(h-1)*z 9*z 16)) +
      ((2*h^(4:ℕ)+2*h^(3:ℕ)*s-6*h^(3:ℕ)-3*h^(2:ℕ)*s+6*h^(2:ℕ)+h*s^(2:ℕ)+h*s-2*h)/(s*(h-1))*z 10*z 13 +
      ((2*h^(2:ℕ)-h*s-5*h-3*s+3)/(h-1)*z 13*z 14 +
      (16*h^(3:ℕ)-h^(2:ℕ)*s-33*h^(2:ℕ)+3*h*s+17*h)/(2*(h-1))*z 13*z 16)))))

theorem readDv2_37 (z : V) :
    quad 0 z (spatial (metric s u) 2 (condition s u 37)) =
      Dv2_37 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade37 _ _),shift_eq spec]
  simp only [readH37 spec e,H37,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL37 spec e]
  simp only [HL37,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY2_5 (h := h),
    motion2 spec e]
  simp [Dv2_37,rate,velocity2,
    Y2_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
