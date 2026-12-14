import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition37
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential37
import AppendixJ.UnmixBrackets0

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

def Dv0_37 (h s : ℂ) (z : V) : ℂ :=
      ((((((-10*h-10*s+10)/(h-1)*z 0*z 8 +
      (-17*h^(2:ℕ)-17*h*s+17*h)/(h-1)*z 0*z 13) +
      ((24*h+24*s-24)/(s)*z 1*z 5 +
      ((-3*h^(3:ℕ)-3*h^(2:ℕ)*s+9*h^(2:ℕ)+9*h*s-9*h+3*s^(2:ℕ)-6*s+3)/(2*h*s*(h-1))*z 2*z 2 +
      (-3*h-3*s+3)/(s)*z 2*z 4))) +
      (((-3*h-3*s+3)/(h-1)*z 2*z 6 +
      (-2*h-2*s+2)/(h-1)*z 2*z 10) +
      ((2*h+2*s-2)/(h-1)*z 2*z 14 +
      ((-4*h-4*s+4)/(h-1)*z 2*z 15 +
      (-h*s-h-s+1)/(h-1)*z 2*z 16)))) +
      (((60*z 3*z 3 +
      -24*z 3*z 7) +
      (96*z 3*z 11 +
      (44*z 3*z 12 +
      (-3*h^(2:ℕ)-3*h*s+3*h-120*s)/(2*s*(h-1))*z 4*z 4))) +
      ((268*z 4*z 6 +
      (122*z 4*z 10 +
      -16*z 4*z 14)) +
      (26*z 4*z 15 +
      (26*h*z 4*z 16 +
      (-6*h-6*s+6)/(s)*z 5*z 5))))) +
      (((((-533*h^(2:ℕ)+3*h*s+1069*h-536)/(2*(h-1))*z 6*z 6 +
      (-228*h^(2:ℕ)+2*h*s+458*h-230)/(h-1)*z 6*z 10) +
      ((16*h^(2:ℕ)-2*h*s-34*h+18)/(h-1)*z 6*z 14 +
      ((-34*h^(2:ℕ)+4*h*s+72*h-38)/(h-1)*z 6*z 15 +
      (-24*h^(3:ℕ)+h^(2:ℕ)*s+49*h^(2:ℕ)+h*s-25*h)/(h-1)*z 6*z 16))) +
      ((-24*z 7*z 11 +
      (-8*z 7*z 12 +
      (6*h+6*s-6)/(h-1)*z 8*z 8)) +
      ((-18*h-18*s+18)/(h-1)*z 8*z 9 +
      ((7*h^(2:ℕ)+4*h*s-10*h-3*s+3)/(h-1)*z 8*z 13 +
      (-10*h^(2:ℕ)-10*h*s+10*h)/(h-1)*z 9*z 13)))) +
      ((((-58*h^(2:ℕ)-10*h*s+106*h-48)/(h-1)*z 10*z 10 +
      (6*h^(2:ℕ)+6*h*s-6*h+4*s)/(h-1)*z 10*z 14) +
      ((-18*h^(2:ℕ)-6*h*s+30*h-12)/(h-1)*z 10*z 15 +
      ((-17*h^(3:ℕ)-3*h^(2:ℕ)*s+31*h^(2:ℕ)-14*h)/(h-1)*z 10*z 16 +
      36*z 11*z 11))) +
      ((36*z 11*z 12 +
      (8*z 12*z 12 +
      (14*h^(3:ℕ)-7*h^(2:ℕ)*s-35*h^(2:ℕ)+3*h*s+21*h)/(2*(h-1))*z 13*z 13)) +
      ((4*h^(2:ℕ)-8*h-2*s+4)/(h-1)*z 14*z 14 +
      ((-4*h^(2:ℕ)+8*h+2*s-4)/(h-1)*z 14*z 15 +
      (-2*h^(3:ℕ)+4*h^(2:ℕ)+h*s-2*h)/(h-1)*z 14*z 16))))))

theorem readDv0_37 (z : V) :
    quad 0 z (spatial (metric s u) 0 (condition s u 37)) =
      Dv0_37 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade37 _ _),shift_eq spec]
  simp only [readH37 spec e,H37,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL37 spec e]
  simp only [HL37,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_5 spec e,
    motion0 spec e]
  simp [Dv0_37,rate,velocity0,
    Y0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
