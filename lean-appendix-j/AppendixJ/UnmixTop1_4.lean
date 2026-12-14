import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce4
import AppendixJ.UnmixLinear4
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

def B1_4 (h s : ℂ) (z : V) : ℂ :=
      ((((-12*z 0*z 7 +
      -8*z 0*z 11) +
      (-8*z 1*z 10 +
      8*z 1*z 14)) +
      ((4*z 1*z 15 +
      (2*h^(2:ℕ)-4*h+2)/(s)*z 3*z 8) +
      ((-h^(3:ℕ)+2*h^(2:ℕ)-h)/(s)*z 3*z 13 +
      (4*h-4)/(s)*z 4*z 5))) +
      ((((-2*h^(2:ℕ)+4*h+4*s-2)/(s)*z 5*z 6 +
      4*z 5*z 10) +
      (-4*z 5*z 14 +
      12*z 7*z 8)) +
      ((16*z 7*z 9 +
      -4*h*z 7*z 13) +
      (4*z 8*z 11 +
      (8*z 9*z 11 +
      -2*h*z 11*z 13)))))

theorem readB1_4 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 4) =
      B1_4 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR4 spec e,R4,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL4 spec e]
  simp only [L4,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY1_7 spec e,
    readE1_2 spec e,
    motion1 spec e]
  simp [B1_4,rate,velocity1,
    Y1_7,
    E1_2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
