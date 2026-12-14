import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce2
import AppendixJ.UnmixLinear2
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

def B0_2 (h s : ℂ) (z : V) : ℂ :=
      (((((4*h)/(h-1)*z 0*z 4 +
      (-22*h*z 0*z 6 +
      -32*h*z 0*z 10)) +
      (8*h*z 0*z 14 +
      (-8*h*z 0*z 15 +
      -4*h^(2:ℕ)*z 0*z 16))) +
      (((-30*h)/(h-1)*z 1*z 3 +
      ((-24*h)/(h-1)*z 1*z 7 +
      (-44*h)/(h-1)*z 1*z 11)) +
      (((-4*h)/(h-1)*z 1*z 12 +
      -4*h*z 2*z 13) +
      ((4*h^(3:ℕ)-8*h^(2:ℕ)+2*h*s+4*h)/(s*(h-1))*z 3*z 5 +
      (-4*h)/(h-1)*z 4*z 8)))) +
      ((((2*h)/(h-1)*z 4*z 9 +
      ((8*h^(2:ℕ))/(h-1)*z 4*z 13 +
      (2*h^(3:ℕ)-4*h^(2:ℕ)-14*h*s+2*h)/(s*(h-1))*z 5*z 11)) +
      ((2*h^(3:ℕ)-4*h^(2:ℕ)+2*h*s+2*h)/(s*(h-1))*z 5*z 12 +
      (10*h*z 6*z 8 +
      -18*h*z 6*z 9))) +
      ((-3*h^(2:ℕ)*z 6*z 13 +
      (12*h*z 8*z 10 +
      -2*h*z 8*z 14)) +
      ((2*h*z 8*z 15 +
      h^(2:ℕ)*z 8*z 16) +
      (-12*h*z 9*z 10 +
      -5*h^(2:ℕ)*z 10*z 13)))))

theorem readB0_2 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 2) =
      B0_2 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR2 spec e,R2,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL2 spec e]
  simp only [L2,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_3 spec e,readY0_7 spec e,
    readE0_2 spec e,
    motion0 spec e]
  simp [B0_2,rate,velocity0,
    Y0_3,Y0_7,
    E0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
