import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity2
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd0_1
import AppendixJ.UnmixEndLinear0_1
import AppendixJ.UnmixEnd2_1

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

def Dt2_0_1 (h s : ℂ) (z : V) : ℂ :=
      (((((-8*h-8*s+8)/(h*s)*z 0*z 5 +
      ((32*h+32*s-32)/(h*s)*z 1*z 8 +
      (-12*h-12*s+12)/(s)*z 1*z 13)) +
      (((8*h+8*s-8)/(h*s)*z 2*z 3 +
      (8*h+8*s-8)/(h*s)*z 2*z 7) +
      ((8*h+8*s-8)/(h*s)*z 2*z 11 +
      (-4*h-4*s+4)/(h*s)*z 2*z 12))) +
      ((((-8*h^(2:ℕ)-8*h*s+8*h-32*s)/(h*s)*z 3*z 6 +
      (-56)/(h)*z 3*z 10) +
      ((32)/(h)*z 3*z 14 +
      (-16)/(h)*z 3*z 15)) +
      ((-18*z 3*z 16 +
      (8*h^(2:ℕ)+8*h*s-8*h-24*s)/(h*s*(h-1))*z 4*z 7) +
      ((8*h^(2:ℕ)+8*h*s-8*h-24*s)/(h*s*(h-1))*z 4*z 11 +
      (8*h-8)/(h*s)*z 4*z 12)))) +
      (((((16*h+16*s-16)/(h*s)*z 5*z 8 +
      (-16*h-16*s+16)/(h*s)*z 5*z 9) +
      ((7*h^(2:ℕ)+3*h*s-11*h+4*s+4)/(h*s)*z 5*z 13 +
      (64)/(h)*z 6*z 7)) +
      (((56)/(h)*z 6*z 11 +
      (-24)/(h)*z 6*z 12) +
      ((32)/(h)*z 7*z 10 +
      (-8*h^(2:ℕ)+16*h-4*s-8)/(h*(h-1)^(2:ℕ))*z 7*z 14))) +
      ((((8)/(h)*z 7*z 15 +
      -4*z 7*z 16) +
      ((-8)/(h)*z 10*z 11 +
      (-40)/(h)*z 10*z 12)) +
      (((16*h^(2:ℕ)-32*h-4*s+16)/(h*(h-1)^(2:ℕ))*z 11*z 14 +
      4*z 11*z 16) +
      ((-16)/(h)*z 12*z 14 +
      z 12*z 16)))))

theorem readDt2_0_1 (z : V) :
    quad 0 z (spatial (metric s u) 2 (lastField (metric s u) bx qx tx 0 1)) =
      Dt2_0_1 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT0_1 spec e,T0_1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL0_1 spec (h := h)]
  simp only [TL0_1,
    show (X (16 : Fin 17) : P) = tx 1 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readT2_1 spec e,
    motion2 spec e]
  simp [Dt2_0_1,rate,velocity2,
    T2_1]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
