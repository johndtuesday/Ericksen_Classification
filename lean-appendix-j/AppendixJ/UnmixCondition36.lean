import AppendixJ.UnmixTop0_16
import AppendixJ.UnmixTop2_2
import AppendixJ.UnmixTop2_4
import AppendixJ.UnmixTransport1_2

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

def H36 (h _s : ℂ) (z : V) : ℂ :=
      (((((2*h-2)*z 0*z 13 +
      (h-1)/(2)*z 2*z 16) +
      (2*z 3*z 7 +
      (2*z 3*z 11 +
      7*z 4*z 10))) +
      ((-3*z 4*z 14 +
      5*z 4*z 15) +
      ((12*h-12)*z 6*z 6 +
      ((3-3*h)*z 6*z 10 +
      (3*h-3)*z 6*z 14)))) +
      ((((h-1)*z 6*z 15 +
      (h^(2:ℕ)-h)/(2)*z 6*z 16) +
      (2*z 7*z 11 +
      (4*z 7*z 12 +
      (1-h)*z 8*z 13))) +
      (((2*h-2)*z 9*z 13 +
      ((6-6*h)*z 10*z 10 +
      (4*h-4)*z 10*z 14)) +
      (2*z 11*z 11 +
      (4*z 11*z 12 +
      (-h^(2:ℕ)+h)/(2)*z 13*z 13)))))

theorem readH36 (z : V) :
    quad 0 z (condition s u 36) =
      H36 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_16 spec e,readB2_2 spec e,readB2_4 spec e,readCq1_2 spec e]
  simp only [B0_16,B2_2,B2_4,H36,Cq1_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
