import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition33
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential33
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

def Dv0_33 (h s : ℂ) (z : V) : ℂ :=
      (((((64*z 0*z 0 +
      -34*z 0*z 8) +
      (128*z 0*z 9 +
      (15*h*z 0*z 13 +
      (24-24*h)/(s)*z 1*z 5))) +
      (((3*h^(2:ℕ)-6*h+21*s+3)/(2*h*s)*z 2*z 2 +
      ((3*h-3)/(s)*z 2*z 4 +
      -21*z 2*z 6)) +
      (-26*z 2*z 10 +
      (26*z 2*z 14 +
      8*z 2*z 15)))) +
      (((-4*h*z 2*z 16 +
      ((4*h-4)/(h+s-1)*z 3*z 3 +
      (12*h^(2:ℕ)+4*h*s-20*h+8)/((h-1)*(h+s-1))*z 3*z 7)) +
      ((4*h)/(h-1)*z 3*z 11 +
      ((3*h)/(2*s)*z 4*z 4 +
      (12-12*h)/(h+s-1)*z 4*z 6))) +
      (((-10*h-4*s+6)/(h+s-1)*z 4*z 10 +
      ((8*h+4*s-4)/(h+s-1)*z 4*z 14 +
      (-2*h+4*s+6)/(h+s-1)*z 4*z 15)) +
      ((-2*h^(2:ℕ)+2*h)/(h+s-1)*z 4*z 16 +
      ((6*h-6)/(s)*z 5*z 5 +
      (101*h^(2:ℕ)+45*h*s-157*h-24*s+56)/(2*(h+s-1))*z 6*z 6))))) +
      (((((52*h^(2:ℕ)+20*h*s-84*h-26*s+32)/(h+s-1)*z 6*z 10 +
      (-20*h^(2:ℕ)-10*h*s+30*h+16*s-10)/(h+s-1)*z 6*z 14) +
      ((34*h^(2:ℕ)+22*h*s-46*h+2*s+12)/(h+s-1)*z 6*z 15 +
      ((10*h^(3:ℕ)+5*h^(2:ℕ)*s-15*h^(2:ℕ)-h*s+5*h)/(h+s-1)*z 6*z 16 +
      (24*h^(2:ℕ)+24*h*s-24*h+4*s)/((h-1)*(h+s-1))*z 7*z 7))) +
      (((36*h^(2:ℕ)+44*h*s-28*h+8*s-8)/((h-1)*(h+s-1))*z 7*z 11 +
      ((2*h*s+2*h-2)/((h-1)*(h+s-1))*z 7*z 12 +
      22*z 8*z 8)) +
      (-50*z 8*z 9 +
      (-13*h*z 8*z 13 +
      64*z 9*z 9)))) +
      (((20*h*z 9*z 13 +
      ((6*h^(2:ℕ)-4*h*s-16*h-10*s+10)/(h+s-1)*z 10*z 10 +
      (-18*h^(2:ℕ)-12*h*s+24*h+10*s-6)/(h+s-1)*z 10*z 14)) +
      ((38*h^(2:ℕ)+32*h*s-44*h-2*s+6)/(h+s-1)*z 10*z 15 +
      ((11*h^(3:ℕ)+8*h^(2:ℕ)*s-14*h^(2:ℕ)-h*s+3*h)/(h+s-1)*z 10*z 16 +
      (16*h^(2:ℕ)+20*h*s-12*h+4*s-4)/((h-1)*(h+s-1))*z 11*z 11))) +
      (((2*h*s+2*h-2)/((h-1)*(h+s-1))*z 11*z 12 +
      ((4-4*h)/(h+s-1)*z 12*z 12 +
      h^(2:ℕ)*z 13*z 13)) +
      ((4*h^(2:ℕ)+4*h*s-4*h-2*s)/(h+s-1)*z 14*z 14 +
      ((-4*h^(2:ℕ)-4*h*s+4*h+2*s)/(h+s-1)*z 14*z 15 +
      (-2*h^(3:ℕ)-2*h^(2:ℕ)*s+2*h^(2:ℕ)+h*s)/(h+s-1)*z 14*z 16))))))

theorem readDv0_33 (z : V) :
    quad 0 z (spatial (metric s u) 0 (condition s u 33)) =
      Dv0_33 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade33 _ _),shift_eq spec]
  simp only [readH33 spec e,H33,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL33 spec e]
  simp only [HL33,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_5 spec e,
    motion0 spec e]
  simp [Dv0_33,rate,velocity0,
    Y0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
