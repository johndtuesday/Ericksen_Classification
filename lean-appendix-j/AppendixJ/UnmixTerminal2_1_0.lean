import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd1_0
import AppendixJ.UnmixEndLinear1_0
import AppendixJ.UnmixBrackets2
import AppendixJ.UnmixRestore2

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

def Dt2_1_0 (h s : ℂ) (z : V) : ℂ :=
      ((((((4*h+4*s-4)/(s)*z 0*z 8 +
      (-3*h^(2:ℕ)-3*h*s+3*h+8*s)/(s)*z 0*z 13) +
      ((4*h^(2:ℕ)+4*h*s-8*h-4*s+4)/(s^(2:ℕ))*z 1*z 5 +
      ((-h^(3:ℕ)-h^(2:ℕ)*s+3*h^(2:ℕ)+3*h*s-3*h+s^(2:ℕ)-2*s+1)/(4*h*s^(2:ℕ))*z 2*z 2 +
      (-h^(2:ℕ)-h*s+2*h+s-1)/(2*s^(2:ℕ))*z 2*z 4))) +
      (((-h-s+1)/(2*s)*z 2*z 6 +
      (-h-s+1)/(s)*z 2*z 10) +
      ((2*h+2*s-2)/(s)*z 2*z 14 +
      ((-h^(2:ℕ)-2*h*s-2*s+1)/(2*s)*z 2*z 16 +
      (2*h-2)/(s)*z 3*z 3)))) +
      ((((-2*h^(2:ℕ)+4*h-4*s-2)/(s*(h-1))*z 3*z 7 +
      (2*h^(2:ℕ)-4*h-4*s+2)/(s*(h-1))*z 3*z 11) +
      ((4*h-4)/(s)*z 3*z 12 +
      ((-h^(2:ℕ)-h*s+h-8*s)/(4*s^(2:ℕ))*z 4*z 4 +
      (6*h-6)/(s)*z 4*z 6))) +
      (((2*h^(2:ℕ)-4*h-2*s+2)/(s*(h-1))*z 4*z 10 +
      ((2*h^(2:ℕ)-4*h+2*s+2)/(s*(h-1))*z 4*z 14 +
      (2)/(h-1)*z 4*z 15)) +
      ((h^(3:ℕ)-2*h^(2:ℕ)+2*h*s+h)/(2*s*(h-1))*z 4*z 16 +
      ((-4*h^(2:ℕ)-4*h*s+8*h+4*s-4)/(s^(2:ℕ))*z 5*z 5 +
      (-15*h^(2:ℕ)+h*s+31*h-24*s-16)/(4*s)*z 6*z 6))))) +
      (((((-h^(2:ℕ)+h*s+3*h-11*s-2)/(s)*z 6*z 10 +
      4*z 6*z 14) +
      (-9*z 6*z 15 +
      (-2*h*z 6*z 16 +
      (-2)/(h-1)*z 7*z 7))) +
      (((-2*h^(2:ℕ)+4*h+2*s-2)/(s*(h-1))*z 7*z 11 +
      (-2*h^(2:ℕ)-2*h*s+2*h-2*s)/(s*(h-1))*z 7*z 12) +
      ((-h-s+1)/(s)*z 8*z 8 +
      ((h^(2:ℕ)-h*s-3*h-8*s+2)/(2*s)*z 8*z 13 +
      (-h^(2:ℕ)-h*s+h+8*s)/(2*s)*z 9*z 13)))) +
      (((-8*z 10*z 10 +
      12*z 10*z 14) +
      (-18*z 10*z 15 +
      (-2*h*z 10*z 16 +
      (4)/(h-1)*z 11*z 11))) +
      (((-5*h^(2:ℕ)-2*h*s+8*h-2*s-3)/(s*(h-1))*z 11*z 12 +
      ((3*h-3)/(s)*z 12*z 12 +
      (2*h^(3:ℕ)+h^(2:ℕ)*s-3*h^(2:ℕ)-2*h*s+h)/(2*s)*z 13*z 13)) +
      (4*z 14*z 14 +
      (3*z 14*z 15 +
      -2*h*z 14*z 16))))))

theorem readDt2_1_0 (z : V) :
    quad 0 z (spatial (metric s u) 2 (lastField (metric s u) bx qx tx 1 0)) =
      Dt2_1_0 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT1_0 spec e,T1_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL1_0 spec e]
  simp only [TL1_0,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY2_7 spec e,
    readE2_2 spec e,readE2_3 spec e,
    motion2 spec e]
  simp [Dt2_1_0,rate,velocity2,
    Y2_7,
    E2_2,E2_3]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
