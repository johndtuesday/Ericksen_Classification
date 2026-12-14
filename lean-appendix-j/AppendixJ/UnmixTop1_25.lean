import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce25
import AppendixJ.UnmixLinear25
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

def B1_25 (h s : ℂ) (z : V) : ℂ :=
      (((((h+s-1)/(s)*z 0*z 8 +
      ((h^(2:ℕ)+h*s-h-4*s)/(2*s)*z 0*z 13 +
      (-3*h^(2:ℕ)-3*h*s+6*h+3*s-3)/(s^(2:ℕ))*z 1*z 5)) +
      (((h^(3:ℕ)+h^(2:ℕ)*s-3*h^(2:ℕ)-3*h*s+3*h-s^(2:ℕ)+2*s-1)/(4*h*s^(2:ℕ))*z 2*z 2 +
      (h^(2:ℕ)+h*s-2*h-s+1)/(2*s^(2:ℕ))*z 2*z 4) +
      ((h+s-1)/(2*s)*z 2*z 6 +
      (3*h^(2:ℕ)+3*h*s-3*h-4*s)/(h*s)*z 2*z 14))) +
      ((((h+s-1)/(s)*z 2*z 15 +
      (2*h+2*s)/(s)*z 3*z 7) +
      ((2*h+2*s)/(s)*z 3*z 11 +
      (h^(2:ℕ)+h*s-h)/(4*s^(2:ℕ))*z 4*z 4)) +
      (((-h-s)/(s)*z 4*z 10 +
      (h+s)/(s)*z 4*z 14) +
      ((h+s)/(s)*z 4*z 15 +
      (-h^(2:ℕ)-h*s+2*h+s-1)/(s^(2:ℕ))*z 5*z 5)))) +
      ((((-h^(2:ℕ)-h*s+h)/(4*s)*z 6*z 6 +
      ((h^(2:ℕ)+h*s-h-13*s)/(s)*z 6*z 10 +
      11*z 6*z 14)) +
      ((5*z 6*z 15 +
      (4*h^(2:ℕ)+4*h*s-4*h)/(s*(h-1))*z 7*z 7) +
      ((6*h^(2:ℕ)+6*h*s-6*h+10*s)/(s*(h-1))*z 7*z 11 +
      (5*h-5)/(s)*z 7*z 12))) +
      ((((-h-s+1)/(s)*z 8*z 8 +
      (3*h+3*s-3)/(s)*z 8*z 9) +
      ((h^(2:ℕ)+h*s-h+2*s)/(2*s)*z 8*z 13 +
      (-h^(2:ℕ)-h*s+h+s)/(s)*z 9*z 13)) +
      ((-4*z 10*z 10 +
      9*z 10*z 14) +
      ((2*h^(2:ℕ)+2*h*s-2*h+10*s)/(s*(h-1))*z 11*z 11 +
      -5*z 14*z 14)))))

theorem readB1_25 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 25) =
      B1_25 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR25 spec e,R25,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL25 spec e]
  simp only [L25,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY1_8 spec e,
    readE1_4 spec e,
    motion1 spec e]
  simp [B1_25,rate,velocity1,
    Y1_8,
    E1_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
