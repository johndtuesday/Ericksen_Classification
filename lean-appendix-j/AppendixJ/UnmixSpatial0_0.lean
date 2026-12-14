import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition0
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw
import AppendixJ.UnmixDifferential0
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

def Dv0_0 (h _s : ℂ) (z : V) : ℂ :=
      (((((72)/(h-1)*z 0*z 4 +
      (-316*z 0*z 6 +
      -112*z 0*z 10)) +
      ((28*z 0*z 14 +
      -36*z 0*z 15) +
      (-14*h*z 0*z 16 +
      (-96)/(h-1)*z 1*z 7))) +
      (((-72)/(h-1)*z 1*z 11 +
      (-10*z 2*z 13 +
      (-32)/(h-1)*z 4*z 8)) +
      (((96)/(h-1)*z 4*z 9 +
      (16*h)/(h-1)*z 4*z 13) +
      ((-8)/(h-1)*z 5*z 7 +
      (-32)/(h-1)*z 5*z 11)))) +
      (((132*z 6*z 8 +
      (-292*z 6*z 9 +
      -70*h*z 6*z 13)) +
      ((36*z 8*z 10 +
      -8*z 8*z 14) +
      (8*z 8*z 15 +
      4*h*z 8*z 16))) +
      (((-108*z 9*z 10 +
      16*z 9*z 14) +
      (-16*z 9*z 15 +
      -8*h*z 9*z 16)) +
      ((-22*h*z 10*z 13 +
      4*h*z 13*z 14) +
      (-4*h*z 13*z 15 +
      -2*h^(2:ℕ)*z 13*z 16)))))

theorem readDv0_0 (z : V) :
    quad 0 z (spatial (metric s u) 0 (condition s u 0)) =
      Dv0_0 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade_first _ _),shift_eq spec]
  simp only [readH0 spec e,H0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL0 spec e]
  simp only [HL0,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    dir_b,dir_q,dir_t]
  simp only [readY0_7 spec e,
    readE0_2 spec e,
    motion0 spec e]
  simp [Dv0_0,rate,velocity0,
    Y0_7,
    E0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
