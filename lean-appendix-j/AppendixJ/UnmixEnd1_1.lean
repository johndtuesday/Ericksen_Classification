import AppendixJ.UnmixTop0_26
import AppendixJ.UnmixTop1_17
import AppendixJ.UnmixTransport0_5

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

def T1_1 (h s : ℂ) (z : V) : ℂ :=
      (((-2*z 0*z 16 +
      (-4*h-4*s+4)/(h*s)*z 2*z 8) +
      ((2*h+2*s-2)/(s)*z 2*z 13 +
      (4*h^(2:ℕ)+4*h*s-4*h+4*s)/(h*s*(h-1))*z 5*z 7)) +
      (((4*h^(2:ℕ)+4*h*s-4*h+4*s)/(h*s*(h-1))*z 5*z 11 +
      6*z 6*z 13) +
      (2*z 8*z 16 +
      (-6*z 10*z 13 +
      z 13*z 14))))

theorem readT1_1 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 1 1) =
      T1_1 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_26 spec e,readB1_17 spec e,readCq0_5 spec e]
  simp only [B0_26,B1_17,T1_1,Cq0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
