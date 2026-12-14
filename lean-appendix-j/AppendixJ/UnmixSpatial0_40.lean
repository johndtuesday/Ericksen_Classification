import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition40
import AppendixJ.MinusRadial
import AppendixJ.EndptRaw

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

def Dv0_40 (h _s : ℂ) (z : V) : ℂ :=
      ((((12*z 0*z 13 +
      ((-6)/(h)*z 2*z 14 +
      (-2)/(h-1)*z 3*z 7)) +
      ((-2)/(h-1)*z 3*z 11 +
      ((28)/(h-1)*z 4*z 10 +
      (-14)/(h-1)*z 4*z 14))) +
      (((20)/(h-1)*z 4*z 15 +
      ((h)/(h-1)*z 4*z 16 +
      48*z 6*z 6)) +
      ((-4*z 6*z 10 +
      2*z 6*z 14) +
      (7*h*z 6*z 16 +
      (-8)/(h-1)*z 7*z 7)))) +
      ((((-6)/(h-1)*z 7*z 11 +
      ((2)/(h-1)*z 7*z 12 +
      -8*z 8*z 13)) +
      (12*z 9*z 13 +
      (-18*z 10*z 10 +
      6*z 10*z 14))) +
      ((-10*z 10*z 15 +
      (3*h*z 10*z 16 +
      (2)/(h-1)*z 11*z 11)) +
      (((2)/(h-1)*z 11*z 12 +
      -4*z 14*z 14) +
      (4*z 14*z 15 +
      2*h*z 14*z 16)))))

theorem readDv0_40 (z : V) :
    quad 0 z (spatial (metric s u) 0 (condition s u 40)) =
      Dv0_40 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (grade40 _ _),shift_eq spec]
  simp only [readH40 spec e,H40,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [(flat40 spec 0).2,add_zero]
  simp only [motion0 spec e]
  simp [Dv0_40,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
