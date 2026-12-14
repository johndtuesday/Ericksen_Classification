import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd1_0
import AppendixJ.UnmixEndLinear1_0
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

def Dt0_1_0 (h s : ℂ) (z : V) : ℂ :=
      ((((((24)/(h-1)*z 0*z 4 +
      -71*z 0*z 6) +
      (-66*z 0*z 10 +
      26*z 0*z 14)) +
      ((-43*z 0*z 15 +
      -9*h*z 0*z 16) +
      ((24)/(h-1)*z 1*z 7 +
      (18)/(h-1)*z 1*z 11))) +
      ((((6-6*h)/(s)*z 1*z 12 +
      (4*h+4*s-4)/(s)*z 2*z 8) +
      ((-2*h^(2:ℕ)-4*h*s-3*s+2)/(2*s)*z 2*z 13 +
      (3-3*h)/(s)*z 3*z 5)) +
      (((h^(2:ℕ)-2*h-10*s+1)/(s*(h-1))*z 4*z 8 +
      (18)/(h-1)*z 4*z 9) +
      ((h^(3:ℕ)-2*h^(2:ℕ)+10*h*s+h)/(2*s*(h-1))*z 4*z 13 +
      (-6*h^(2:ℕ)-4*h*s+8*h-6*s-2)/(s*(h-1))*z 5*z 7)))) +
      (((((-7*h^(2:ℕ)-4*h*s+10*h-3)/(s*(h-1))*z 5*z 11 +
      (1-h)/(s)*z 5*z 12) +
      ((4*h^(2:ℕ)+4*h*s-4*h+29*s)/(s)*z 6*z 8 +
      -67*z 6*z 9)) +
      (((-2*h^(3:ℕ)-2*h^(2:ℕ)*s+2*h^(2:ℕ)-17*h*s)/(s)*z 6*z 13 +
      (4*h^(2:ℕ)+4*h*s-4*h+31*s)/(s)*z 8*z 10) +
      (-8*z 8*z 14 +
      19*z 8*z 15))) +
      (((5*h*z 8*z 16 +
      -67*z 9*z 10) +
      (20*z 9*z 14 +
      -18*z 9*z 15)) +
      ((-7*h*z 9*z 16 +
      (-2*h^(3:ℕ)-2*h^(2:ℕ)*s+2*h^(2:ℕ)-5*h*s)/(s)*z 10*z 13) +
      (3*h*z 13*z 14 +
      ((-5*h)/(2)*z 13*z 15 +
      -2*h^(2:ℕ)*z 13*z 16))))))

theorem readDt0_1_0 (z : V) :
    quad 0 z (spatial (metric s u) 0 (lastField (metric s u) bx qx tx 1 0)) =
      Dt0_1_0 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT1_0 spec e,T1_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL1_0 spec e]
  simp only [TL1_0,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_7 spec e,
    readE0_2 spec e,readE0_3 spec e,
    motion0 spec e]
  simp [Dt0_1_0,rate,velocity0,
    Y0_7,
    E0_2,E0_3]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
