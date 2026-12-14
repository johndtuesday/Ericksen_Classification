import AppendixJ.UnmixPolar
import AppendixJ.UnmixVelocity0
import AppendixJ.NormalForcing
import AppendixJ.UnmixCondition22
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

def Dv0_22 (h _s : ℂ) (z : V) : ℂ :=
      (((((16)/(h-1)*z 3*z 7 +
      (16)/(h-1)*z 3*z 11) +
      ((64)/(h-1)*z 4*z 10 +
      ((-36)/(h-1)*z 4*z 14 +
      (32)/(h-1)*z 4*z 15))) +
      (((2*h)/(h-1)*z 4*z 16 +
      72*z 6*z 6) +
      (-48*z 6*z 10 +
      (32*z 6*z 14 +
      -32*z 6*z 15)))) +
      (((-8*h*z 6*z 16 +
      (8)/(h-1)*z 7*z 7) +
      ((8)/(h-1)*z 7*z 12 +
      (-40*z 10*z 10 +
      24*z 10*z 14))) +
      ((-16*z 10*z 15 +
      -4*h*z 10*z 16) +
      ((-8)/(h-1)*z 11*z 11 +
      ((8)/(h-1)*z 11*z 12 +
      -8*h*z 13*z 13)))))

theorem readDv0_22 (z : V) :
    quad 0 z (spatial (metric s u) 0 (condition s u 22)) =
      Dv0_22 h s z := by
  have f := Normal.forcing spec 0
  rw [radial_second _ _ (along f _) (Ends.gradeRow29 _ _),shift_eq spec]
  simp only [readH22 spec e,H22,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [(Ends.starts29 spec 0).2,add_zero]
  simp only [motion0 spec e]
  simp [Dv0_22,rate,velocity0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
