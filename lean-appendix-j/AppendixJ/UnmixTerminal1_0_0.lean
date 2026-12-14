import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixEnd0_0
import AppendixJ.UnmixEndLinear0_0
import AppendixJ.UnmixRestore1
import AppendixJ.UnmixEnd1_0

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

def Dt1_0_0 (h s : ℂ) (z : V) : ℂ :=
      (((((12)/(h-1)*z 0*z 4 +
      (-26*z 0*z 6 +
      -27*z 0*z 10)) +
      ((18*z 0*z 14 +
      -19*z 0*z 15) +
      (-6*h*z 0*z 16 +
      (16)/(h-1)*z 1*z 7))) +
      ((((12)/(h-1)*z 1*z 11 +
      (9-9*h)/(s)*z 1*z 12) +
      ((5*h+5*s-5)/(s)*z 2*z 8 +
      (-2*h^(2:ℕ)-5*h*s-h-5*s+3)/(2*s)*z 2*z 13)) +
      (((6-6*h)/(s)*z 3*z 5 +
      (h^(2:ℕ)-2*h-6*s+1)/(s*(h-1))*z 4*z 8) +
      ((8)/(h-1)*z 4*z 9 +
      (h^(3:ℕ)-2*h^(2:ℕ)+3*h*s+h)/(s*(h-1))*z 4*z 13)))) +
      (((((-7*h^(2:ℕ)-4*h*s+10*h-8*s-3)/(s*(h-1))*z 5*z 7 +
      (-10*h^(2:ℕ)-4*h*s+16*h-4*s-6)/(s*(h-1))*z 5*z 11) +
      ((8*h-8)/(s)*z 5*z 12 +
      15*z 6*z 8)) +
      ((-22*z 6*z 9 +
      -7*h*z 6*z 13) +
      (21*z 8*z 10 +
      12*z 8*z 14))) +
      (((5*z 8*z 15 +
      -3*h*z 8*z 16) +
      (-28*z 9*z 10 +
      3*z 9*z 14)) +
      ((6*z 9*z 15 +
      -2*h*z 10*z 13) +
      (-2*h*z 13*z 14 +
      (3*h)/(2)*z 13*z 15)))))

theorem readDt1_0_0 (z : V) :
    quad 0 z (spatial (metric s u) 1 (lastField (metric s u) bx qx tx 0 0)) =
      Dt1_0_0 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq spec]
  simp only [readT0_0 spec e,T0_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL0_0 spec (h := h)]
  simp only [TL0_0,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE1_1 spec e,
    readT1_0 spec e,
    motion1 spec e]
  simp [Dt1_0_0,rate,velocity1,
    E1_1,
    T1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
