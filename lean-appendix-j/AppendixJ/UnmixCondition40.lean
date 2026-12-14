import AppendixJ.UnmixTop1_11
import AppendixJ.UnmixTop2_4
import AppendixJ.UnmixTransport2_1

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

def H40 (h _s : ℂ) (z : V) : ℂ :=
      ((((2*z 0*z 13 +
      (-6)/(h)*z 2*z 14) +
      ((3)/(2)*z 2*z 16 +
      ((-2)/(h-1)*z 3*z 7 +
      (-2)/(h-1)*z 3*z 11))) +
      (((5)/(h-1)*z 4*z 10 +
      (-3)/(h-1)*z 4*z 14) +
      ((3)/(h-1)*z 4*z 15 +
      (8*z 6*z 6 +
      z 6*z 10)))) +
      (((3*z 6*z 14 +
      z 6*z 15) +
      ((h)/(2)*z 6*z 16 +
      ((-4)/(h-1)*z 7*z 7 +
      (-4)/(h-1)*z 7*z 11))) +
      (((4)/(h-1)*z 7*z 12 +
      (-2*z 8*z 13 +
      2*z 9*z 13)) +
      (-2*z 10*z 10 +
      (4*z 10*z 14 +
      (4)/(h-1)*z 11*z 12)))))

theorem readH40 (z : V) :
    quad 0 z (condition s u 40) =
      H40 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB1_11 spec e,readB2_4 spec e,readCq2_1 spec e]
  simp only [B1_11,B2_4,H40,Cq2_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
