import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixForce11
import AppendixJ.UnmixLinear11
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

def B0_11 (h _s : ℂ) (z : V) : ℂ :=
      ((((-12*h*z 1*z 13 +
      -8*z 2*z 12) +
      (-26*h*z 3*z 6 +
      (-28*h*z 3*z 10 +
      6*h*z 3*z 14))) +
      ((-8*h*z 3*z 15 +
      -5*h^(2:ℕ)*z 3*z 16) +
      ((-10*h)/(h-1)*z 4*z 7 +
      ((-10*h)/(h-1)*z 4*z 11 +
      -2*h*z 5*z 13)))) +
      (((-8*h*z 6*z 7 +
      -2*h*z 6*z 11) +
      (-10*h*z 6*z 12 +
      (-4*h*z 7*z 10 +
      4*h*z 7*z 14))) +
      ((-4*h*z 7*z 15 +
      -2*h^(2:ℕ)*z 7*z 16) +
      (-16*h*z 10*z 12 +
      (-2*h*z 11*z 14 +
      -2*h*z 12*z 14)))))

theorem readB0_11 (z : V) :
    quad 0 z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 11) =
      B0_11 h s z := by
  have f := Normal.forcing spec 0
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec]
  simp only [readR11 spec e,R11,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL11 spec e]
  simp only [L11,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE0_4 spec e,
    motion0 spec e]
  simp [B0_11,rate,velocity0,
    E0_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
