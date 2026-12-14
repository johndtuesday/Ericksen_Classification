import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd2_1
import AppendixJ.UnmixEndLinear2_1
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

def Dt0_2_1 (h s : ℂ) (z : V) : ℂ :=
      ((((((-20*h-20*s+20)/(h*s)*z 0*z 5 +
      (48*h+48*s-48)/(h*s)*z 1*z 8) +
      ((-18*h-18*s+18)/(s)*z 1*z 13 +
      (12*h+12*s-12)/(h*s)*z 2*z 3)) +
      (((12*h+12*s-12)/(h*s)*z 2*z 7 +
      (12*h+12*s-12)/(h*s)*z 2*z 11) +
      ((-4*h-4*s+4)/(h*s)*z 2*z 12 +
      (-12*h^(2:ℕ)-12*h*s+12*h-84*s)/(h*s)*z 3*z 6))) +
      ((((-140)/(h)*z 3*z 10 +
      (72)/(h)*z 3*z 14) +
      ((-64)/(h)*z 3*z 15 +
      -30*z 3*z 16)) +
      (((12*h^(2:ℕ)+12*h*s-12*h-48*s)/(h*s*(h-1))*z 4*z 7 +
      (12*h^(2:ℕ)+12*h*s-12*h-48*s)/(h*s*(h-1))*z 4*z 11) +
      ((12*h-12)/(h*s)*z 4*z 12 +
      (16*h+16*s-16)/(h*s)*z 5*z 8)))) +
      (((((-36*h-36*s+36)/(h*s)*z 5*z 9 +
      (13*h^(2:ℕ)+7*h*s-19*h+6*s+6)/(h*s)*z 5*z 13) +
      ((152)/(h)*z 6*z 7 +
      (116)/(h)*z 6*z 11)) +
      (((-8*h^(2:ℕ)+16*h-52*s-8)/(h*s)*z 6*z 12 +
      (76)/(h)*z 7*z 10) +
      ((-20)/(h)*z 7*z 14 +
      (28)/(h)*z 7*z 15))) +
      ((((-36)/(h)*z 10*z 11 +
      (-8*h^(2:ℕ)+16*h-68*s-8)/(h*s)*z 10*z 12) +
      ((40)/(h)*z 11*z 14 +
      (-16)/(h)*z 11*z 15)) +
      ((-4*z 11*z 16 +
      (36)/(h)*z 12*z 14) +
      ((-28)/(h)*z 12*z 15 +
      -23*z 12*z 16)))))

theorem readDt0_2_1 (z : V) :
    quad 0 z (spatial (metric s u) 0 (lastField (metric s u) bx qx tx 2 1)) =
      Dt0_2_1 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT2_1 spec e,T2_1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL2_1 spec e]
  simp only [TL2_1,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_8 spec e,
    readE0_4 spec e,
    motion0 spec e]
  simp [Dt0_2_1,rate,velocity0,
    Y0_8,
    E0_4]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
