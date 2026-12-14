import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce25
import AppendixJ.UnmixLinear25
import AppendixJ.UnmixBrackets0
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

def B0_25 (h s : ℂ) (z : V) : ℂ :=
      (((((-3*h-3*s+3)/(s)*z 0*z 5 +
      (6*h+6*s-6)/(s)*z 1*z 8) +
      ((-2*h^(2:ℕ)-2*h*s+2*h+6*s)/(s)*z 1*z 13 +
      ((2*h+2*s-2)/(s)*z 2*z 3 +
      (2*h+2*s-2)/(s)*z 2*z 7))) +
      (((2*h+2*s-2)/(s)*z 2*z 11 +
      ((-h^(2:ℕ)-h*s+h+4*s)/(h*s)*z 2*z 12 +
      (-2*h^(2:ℕ)-2*h*s+2*h+5*s)/(s)*z 3*z 6)) +
      (5*z 3*z 14 +
      ((2*h^(2:ℕ)+2*h*s-2*h-s)/(s*(h-1))*z 4*z 7 +
      (2*h^(2:ℕ)+2*h*s-2*h-s)/(s*(h-1))*z 4*z 11)))) +
      ((((4*h+4*s-4)/(s)*z 5*z 8 +
      ((-4*h-4*s+4)/(s)*z 5*z 9 +
      z 5*z 13)) +
      (20*z 6*z 7 +
      (15*z 6*z 11 +
      -z 6*z 12))) +
      ((10*z 7*z 10 +
      (-4*z 7*z 14 +
      4*z 7*z 15)) +
      ((-h)/(2)*z 7*z 16 +
      (-2*z 10*z 11 +
      5*z 11*z 14)))))

theorem readB0_25 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 25) =
      B0_25 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR25 spec e,R25,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL25 spec e]
  simp only [L25,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_8 spec e,
    readE0_4 spec e,
    motion0 spec e]
  simp [B0_25,rate,velocity0,
    Y0_8,
    E0_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
