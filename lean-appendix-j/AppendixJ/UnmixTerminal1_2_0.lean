import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd2_0
import AppendixJ.UnmixEndLinear2_0
import AppendixJ.UnmixBrackets1
import AppendixJ.UnmixRestore1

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

def Dt1_2_0 (h s : ℂ) (z : V) : ℂ :=
      ((((((-h^(2:ℕ)-h*s+h+2*s)/(s)*z 0*z 13 +
      (4*h^(2:ℕ)+4*h*s-8*h-4*s+4)/(s^(2:ℕ))*z 1*z 5) +
      ((-h^(3:ℕ)-h^(2:ℕ)*s+3*h^(2:ℕ)+3*h*s-3*h+s^(2:ℕ)-2*s+1)/(4*h*s^(2:ℕ))*z 2*z 2 +
      (-h^(2:ℕ)-h*s+2*h+s-1)/(2*s^(2:ℕ))*z 2*z 4)) +
      (((-h-s+1)/(2*s)*z 2*z 6 +
      (-3*h^(2:ℕ)-3*h*s+3*h+6*s)/(h*s)*z 2*z 14) +
      ((-h-s+1)/(s)*z 2*z 15 +
      (-z 2*z 16 +
      (-2*h^(2:ℕ)-2*h*s+2*h-2*s)/(s*(h-1))*z 3*z 7)))) +
      ((((-2*h^(2:ℕ)-2*h*s+2*h-2*s)/(s*(h-1))*z 3*z 11 +
      (4*h-4)/(s)*z 3*z 12) +
      ((-h^(2:ℕ)-h*s+h)/(4*s^(2:ℕ))*z 4*z 4 +
      ((h^(2:ℕ)+h*s-h-3*s)/(s*(h-1))*z 4*z 10 +
      (h^(2:ℕ)-h*s-3*h+3*s+2)/(s*(h-1))*z 4*z 14))) +
      (((-h^(2:ℕ)-h*s+h+3*s)/(s*(h-1))*z 4*z 15 +
      (-h^(2:ℕ)+h)/(s)*z 4*z 16) +
      ((-4*h^(2:ℕ)-4*h*s+8*h+4*s-4)/(s^(2:ℕ))*z 5*z 5 +
      ((h^(2:ℕ)+h*s-h+8*s)/(4*s)*z 6*z 6 +
      (-h^(2:ℕ)-h*s+h+17*s)/(s)*z 6*z 10))))) +
      ((((-17*z 6*z 14 +
      -7*z 6*z 15) +
      ((-4*h^(2:ℕ)-4*h*s+4*h-20*s)/(s*(h-1))*z 7*z 7 +
      (-6*h^(2:ℕ)-6*h*s+6*h-34*s)/(s*(h-1))*z 7*z 11)) +
      (((5*h-5)/(s)*z 7*z 12 +
      (-2*h-2*s+2)/(s)*z 8*z 8) +
      ((-6*h-6*s+6)/(s)*z 8*z 9 +
      ((3*h^(2:ℕ)+2*h*s-4*h-2*s+1)/(s)*z 8*z 13 +
      (5*h^(2:ℕ)+5*h*s-5*h-4*s)/(2*s)*z 9*z 13)))) +
      (((4*z 10*z 10 +
      -4*z 10*z 14) +
      (-h*z 10*z 16 +
      ((-2*h^(2:ℕ)-2*h*s+2*h-14*s)/(s*(h-1))*z 11*z 11 +
      (3*h-3)/(s)*z 11*z 12))) +
      (((1-h)/(s)*z 12*z 12 +
      (-2*h^(3:ℕ)-h^(2:ℕ)*s+3*h^(2:ℕ)+h*s-h)/(2*s)*z 13*z 13) +
      (-2*z 14*z 14 +
      (-7*z 14*z 15 +
      h*z 14*z 16))))))

theorem readDt1_2_0 (z : V) :
    quad 0 z (spatial (metric s u) 1 (lastField (metric s u) bx qx tx 2 0)) =
      Dt1_2_0 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT2_0 spec e,T2_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL2_0 spec e]
  simp only [TL2_0,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY1_8 spec e,
    readE1_4 spec e,
    motion1 spec e]
  simp [Dt1_2_0,rate,velocity1,
    Y1_8,
    E1_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
