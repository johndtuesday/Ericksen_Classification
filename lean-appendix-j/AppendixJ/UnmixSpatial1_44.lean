import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition44
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential44
import AppendixJ.UnmixBrackets1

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

def Dv1_44 (h s : ℂ) (z : V) : ℂ :=
      ((((((2*h^(2:ℕ)+2*h*s-4*h-2*s+2)/(s^(2:ℕ))*z 0*z 5 +
      (-8*h^(2:ℕ)-8*h*s+16*h+8*s-8)/(s^(2:ℕ))*z 1*z 8) +
      ((3*h^(3:ℕ)+3*h^(2:ℕ)*s-6*h^(2:ℕ)-3*h*s+3*h)/(s^(2:ℕ))*z 1*z 13 +
      (-2*h^(2:ℕ)-2*h*s+4*h+2*s-2)/(s^(2:ℕ))*z 2*z 3)) +
      (((-2*h^(2:ℕ)-2*h*s+4*h+2*s-2)/(s^(2:ℕ))*z 2*z 7 +
      (-2*h^(2:ℕ)-2*h*s+4*h+2*s-2)/(s^(2:ℕ))*z 2*z 11) +
      ((4*h^(3:ℕ)+4*h^(2:ℕ)*s-8*h^(2:ℕ)-2*h*s+4*h-2*s)/(h*s^(2:ℕ))*z 2*z 12 +
      (2*h^(3:ℕ)+2*h^(2:ℕ)*s-4*h^(2:ℕ)+6*h*s+2*h-8*s)/(s^(2:ℕ))*z 3*z 6))) +
      ((((8*h^(2:ℕ)+2*h*s-14*h+4*s+6)/(s*(h-1))*z 3*z 10 +
      (-8*h^(2:ℕ)-2*h*s+14*h-4*s-6)/(s*(h-1))*z 3*z 14) +
      ((-2*h*s-2*h-4*s+2)/(s*(h-1))*z 3*z 15 +
      (2*h^(2:ℕ)-2*h)/(s)*z 3*z 16)) +
      (((-2*h^(4:ℕ)-2*h^(3:ℕ)*s+6*h^(3:ℕ)+8*h^(2:ℕ)*s-6*h^(2:ℕ)-4*h*s^(2:ℕ)-14*h*s+2*h+8*s^(2:ℕ)+8*s)/(s^(2:ℕ)*(h-1)^(2:ℕ))*z 4*z 7 +
      (-2*h^(4:ℕ)-2*h^(3:ℕ)*s+6*h^(3:ℕ)+8*h^(2:ℕ)*s-6*h^(2:ℕ)-4*h*s^(2:ℕ)-14*h*s+2*h+8*s^(2:ℕ)+8*s)/(s^(2:ℕ)*(h-1)^(2:ℕ))*z 4*z 11) +
      ((2*h*s+2*h-4*s-2)/(s^(2:ℕ))*z 4*z 12 +
      (-6*h^(2:ℕ)-6*h*s+12*h+6*s-6)/(s^(2:ℕ))*z 5*z 8)))) +
      (((((10*h^(2:ℕ)+10*h*s-20*h-10*s+10)/(s^(2:ℕ))*z 5*z 9 +
      (h^(3:ℕ)+2*h^(2:ℕ)*s-h^(2:ℕ)-2*h*s-h+1)/(s^(2:ℕ))*z 5*z 13) +
      ((-16*h^(2:ℕ)+32*h-32*s-16)/(s*(h-1))*z 6*z 7 +
      (-8*h^(2:ℕ)+16*h-32*s-8)/(s*(h-1))*z 6*z 11)) +
      (((20*h-20)/(s)*z 6*z 12 +
      (-2*h^(2:ℕ)+4*h*s+8*h+4*s-6)/(s*(h-1))*z 7*z 10) +
      ((-8*h^(2:ℕ)-14*h*s+2*h-20*s+6)/(s*(h-1))*z 7*z 14 +
      (-10*h^(2:ℕ)-8*h*s+12*h-20*s-2)/(s*(h-1))*z 7*z 15))) +
      ((((-2*h^(3:ℕ)+4*h^(2:ℕ)+8*h*s-2*h)/(s*(h-1))*z 7*z 16 +
      (2*h^(2:ℕ)+2*h*s-2*h+8*s)/(s*(h-1))*z 10*z 11) +
      ((16*h^(2:ℕ)-32*h-4*s+16)/(s*(h-1))*z 10*z 12 +
      (-12*h^(2:ℕ)-12*h*s+12*h-24*s)/(s*(h-1))*z 11*z 14)) +
      (((-6*h^(2:ℕ)-6*h*s+6*h-24*s)/(s*(h-1))*z 11*z 15 +
      (8*h)/(h-1)*z 11*z 16) +
      ((-22*h^(2:ℕ)+44*h+4*s-22)/(s*(h-1))*z 12*z 14 +
      (-2*h^(2:ℕ)+4*h+4*s-2)/(s*(h-1))*z 12*z 15)))))

theorem readDv1_44 (z : V) :
    quad 0 z (spatial (metric s u) 1 (condition s u 44)) =
      Dv1_44 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade44 _ _),shift_eq spec]
  simp only [readH44 spec e,H44,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL44 spec e]
  simp only [HL44,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY1_5 spec e,
    motion1 spec e]
  simp [Dv1_44,rate,velocity1,
    Y1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
