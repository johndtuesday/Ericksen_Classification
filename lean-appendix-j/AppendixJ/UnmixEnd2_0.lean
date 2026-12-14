import AppendixJ.UnmixTop0_25
import AppendixJ.UnmixTop2_9
import AppendixJ.UnmixTop2_17
import AppendixJ.UnmixTransport1_1
import AppendixJ.UnmixTransport1_5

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

def T2_0 (h s : ℂ) (z : V) : ℂ :=
      (((((-3*h-3*s+3)/(s)*z 1*z 8 +
      ((h^(2:ℕ)+h*s-h-2*s)/(s)*z 1*z 13 +
      (-h-s+1)/(s)*z 2*z 3)) +
      ((-h-s+1)/(s)*z 2*z 7 +
      ((-h-s+1)/(s)*z 2*z 11 +
      (-2)/(h)*z 2*z 12))) +
      (((h^(2:ℕ)+h*s-h-s)/(s)*z 3*z 6 +
      (-2*z 3*z 14 +
      -2*z 3*z 15)) +
      (((-h^(2:ℕ)-h*s+h+3*s)/(s*(h-1))*z 4*z 7 +
      (-h^(2:ℕ)-h*s+h+3*s)/(s*(h-1))*z 4*z 11) +
      ((2-2*h)/(s)*z 4*z 12 +
      (h+s-1)/(s)*z 5*z 8)))) +
      ((((3*h+3*s-3)/(s)*z 5*z 9 +
      ((-2*h^(2:ℕ)-h*s+3*h+s-1)/(s)*z 5*z 13 +
      -12*z 6*z 7)) +
      (-9*z 6*z 11 +
      (z 6*z 12 +
      -4*z 7*z 10))) +
      ((-z 7*z 14 +
      (-4*z 7*z 15 +
      (h)/(2)*z 7*z 16)) +
      ((-2*z 10*z 11 +
      -z 10*z 12) +
      (-3*z 11*z 14 +
      z 12*z 14)))))

theorem readT2_0 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 2 0) =
      T2_0 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_25 spec e,readB2_9 spec e,readB2_17 spec e,readCq1_1 spec e,readCq1_5 spec e]
  simp only [B0_25,B2_9,B2_17,T2_0,Cq1_1,Cq1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
