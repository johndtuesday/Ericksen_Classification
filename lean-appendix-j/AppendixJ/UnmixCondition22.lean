import AppendixJ.UnmixTop2_2
import AppendixJ.UnmixTop2_4
import AppendixJ.UnmixTop2_6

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

def H22 (h _s : ℂ) (z : V) : ℂ :=
      ((((8)/(h-1)*z 3*z 7 +
      ((8)/(h-1)*z 3*z 11 +
      (12)/(h-1)*z 4*z 10)) +
      (((-8)/(h-1)*z 4*z 14 +
      (4)/(h-1)*z 4*z 15) +
      (12*z 6*z 6 +
      -4*z 6*z 10))) +
      ((4*z 6*z 14 +
      (-4*z 6*z 15 +
      -2*h*z 6*z 16)) +
      (((4)/(h-1)*z 7*z 7 +
      -4*z 10*z 10) +
      ((-4)/(h-1)*z 11*z 11 +
      -2*h*z 13*z 13))))

theorem readH22 (z : V) :
    quad 0 z (condition s u 22) =
      H22 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB2_2 spec e,readB2_4 spec e,readB2_6 spec e]
  simp only [B2_2,B2_4,B2_6,H22]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
