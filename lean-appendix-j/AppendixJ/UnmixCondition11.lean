import AppendixJ.UnmixTop1_2
import AppendixJ.UnmixTop1_4
import AppendixJ.UnmixTop1_6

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

def H11 (h s : ℂ) (z : V) : ℂ :=
      ((((-4)/(h-1)*z 0*z 7 +
      ((-8)/(h-1)*z 0*z 11 +
      (8)/(h-1)*z 1*z 10)) +
      (((-8)/(h-1)*z 1*z 14 +
      (-4)/(h-1)*z 1*z 15) +
      ((-4)/(s)*z 4*z 5 +
      (-4)/(h-1)*z 5*z 6))) +
      ((((-4)/(h-1)*z 5*z 10 +
      (4)/(h-1)*z 5*z 14) +
      ((-4)/(h-1)*z 7*z 8 +
      (-20)/(h-1)*z 7*z 9)) +
      (((-2*h)/(h-1)*z 7*z 13 +
      (4)/(h-1)*z 8*z 11) +
      ((-12)/(h-1)*z 9*z 11 +
      (-4*h)/(h-1)*z 11*z 13))))

theorem readH11 (z : V) :
    quad 0 z (condition s u 11) =
      H11 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB1_2 spec e,readB1_4 spec e,readB1_6 spec e]
  simp only [B1_2,B1_4,B1_6,H11]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
