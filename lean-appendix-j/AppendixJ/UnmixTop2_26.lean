import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce26
import AppendixJ.UnmixLinear26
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

def B2_26 (h s : ℂ) (z : V) : ℂ :=
      (((((h+s-1)/(s)*z 0*z 8 +
      ((h^(2:ℕ)+h*s-h)/(2*s)*z 0*z 13 +
      (-3*h^(2:ℕ)-3*h*s+6*h+3*s-3)/(s^(2:ℕ))*z 1*z 5)) +
      (((h^(3:ℕ)+h^(2:ℕ)*s-3*h^(2:ℕ)-3*h*s+3*h-s^(2:ℕ)+2*s-1)/(4*h*s^(2:ℕ))*z 2*z 2 +
      (h^(2:ℕ)+h*s-2*h-s+1)/(2*s^(2:ℕ))*z 2*z 4) +
      ((h+s-1)/(2*s)*z 2*z 6 +
      (h+s-1)/(s)*z 2*z 10))) +
      (((-h^(2:ℕ)+2*h+s-1)/(2*s)*z 2*z 16 +
      ((2-2*h)/(s)*z 3*z 3 +
      (2*h-2)/(s)*z 3*z 7)) +
      (((2-2*h)/(s)*z 3*z 11 +
      (5-5*h)/(s)*z 3*z 12) +
      ((h^(2:ℕ)+h*s-h+8*s)/(4*s^(2:ℕ))*z 4*z 4 +
      (6-6*h)/(s)*z 4*z 6)))) +
      ((((2-2*h)/(s)*z 4*z 10 +
      ((2-2*h)/(s)*z 4*z 14 +
      (-h^(2:ℕ)+h)/(2*s)*z 4*z 16)) +
      (((h^(2:ℕ)+h*s-2*h-s+1)/(s^(2:ℕ))*z 5*z 5 +
      (15*h^(2:ℕ)-h*s-31*h+16)/(4*s)*z 6*z 6) +
      ((h^(2:ℕ)-h*s-3*h+2)/(s)*z 6*z 10 +
      -2*h*z 6*z 16))) +
      (((2*h-2)/(s)*z 7*z 11 +
      ((-4*h-4*s+4)/(s)*z 8*z 8 +
      (h+s-1)/(s)*z 8*z 9)) +
      (((h^(2:ℕ)+2*h*s-1)/(s)*z 8*z 13 +
      (2*h-2)/(s)*z 11*z 12) +
      ((-h^(3:ℕ)+2*h^(2:ℕ)-4*h*s-h)/(2*s)*z 13*z 13 +
      -3*z 14*z 14)))))

theorem readB2_26 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 26) =
      B2_26 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR26 spec e,R26,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL26 spec e]
  simp only [L26,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE2_3 spec e,
    motion2 spec e]
  simp [B2_26,rate,velocity2,
    E2_3]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
