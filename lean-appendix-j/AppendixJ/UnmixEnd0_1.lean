import AppendixJ.UnmixTop0_3
import AppendixJ.UnmixTop0_7
import AppendixJ.UnmixTop0_17
import AppendixJ.UnmixTop1_14
import AppendixJ.UnmixTransport0_3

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

def T0_1 (h s : ℂ) (z : V) : ℂ :=
      (((2*z 1*z 16 +
      (-4*h-4*s+4)/(h*s)*z 2*z 5) +
      (2*z 5*z 16 +
      (-4*s)/(h*(h-1)^(2:ℕ))*z 7*z 8)) +
      ((2*z 7*z 13 +
      (-4*s)/(h*(h-1)^(2:ℕ))*z 8*z 11) +
      (2*z 11*z 13 +
      -z 12*z 13)))

theorem readT0_1 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 0 1) =
      T0_1 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_3 spec e,readB0_7 spec e,readB0_17 spec e,readB1_14 spec e,readCq0_3 spec e]
  simp only [B0_3,B0_7,B0_17,B1_14,T0_1,Cq0_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
