import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity1
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition11
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential11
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

def Dv1_11 (h s : ℂ) (z : V) : ℂ :=
      (((((-16)/((h-1)^(2:ℕ))*z 0*z 4 +
      ((24)/(h-1)*z 0*z 6 +
      (20)/(h-1)*z 0*z 10)) +
      (((-28)/(h-1)*z 0*z 14 +
      (20)/(h-1)*z 0*z 15) +
      ((8*h)/(h-1)*z 0*z 16 +
      (-64)/((h-1)^(2:ℕ))*z 1*z 7))) +
      (((-48)/((h-1)^(2:ℕ))*z 1*z 11 +
      ((24)/(s)*z 1*z 12 +
      (-8*h-8*s+8)/(s*(h-1))*z 2*z 8)) +
      (((4*h*s+4*h+8*s-4)/(s*(h-1))*z 2*z 13 +
      (8)/(s)*z 3*z 5) +
      ((4*h^(2:ℕ)-8*h+8*s+4)/(s*(h-1)^(2:ℕ))*z 4*z 8 +
      (-6*h^(3:ℕ)+12*h^(2:ℕ)-4*h*s-6*h)/(s*(h-1)^(2:ℕ))*z 4*z 13)))) +
      ((((40*h^(2:ℕ)+8*h*s-72*h+24*s+32)/(s*(h-1)^(2:ℕ))*z 5*z 7 +
      ((24*h^(2:ℕ)+8*h*s-40*h+8*s+16)/(s*(h-1)^(2:ℕ))*z 5*z 11 +
      (-16)/(s)*z 5*z 12)) +
      (((40)/(h-1)*z 6*z 9 +
      (-4*h)/(h-1)*z 6*z 13) +
      ((-12)/(h-1)*z 8*z 10 +
      (-36)/(h-1)*z 8*z 14))) +
      (((-4)/(h-1)*z 8*z 15 +
      ((4*h)/(h-1)*z 8*z 16 +
      (72)/(h-1)*z 9*z 10)) +
      (((-32)/(h-1)*z 9*z 14 +
      (-16)/(h-1)*z 9*z 15) +
      ((4*h)/(h-1)*z 13*z 14 +
      (-4*h)/(h-1)*z 13*z 15)))))

theorem readDv1_11 (z : V) :
    quad 0 z (spatial (metric s u) 1 (condition s u 11)) =
      Dv1_11 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (Ends.gradeRow18 _ _),shift_eq spec]
  simp only [readH11 spec e,H11,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL11 spec e]
  simp only [HL11,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readE1_1 spec e,readE1_5 spec e,
    readT1_0 spec e,
    motion1 spec e]
  simp [Dv1_11,rate,velocity1,
    E1_1,E1_5,
    T1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
