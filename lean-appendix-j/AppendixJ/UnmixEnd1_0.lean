import AppendixJ.UnmixTop0_4
import AppendixJ.UnmixTop0_26
import AppendixJ.UnmixTop1_9
import AppendixJ.UnmixTop1_17
import AppendixJ.UnmixTransport0_1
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

def T1_0 (h s : ℂ) (z : V) : ℂ :=
      (((((4)/(h-1)*z 0*z 4 +
      (-9*z 0*z 6 +
      -8*z 0*z 10)) +
      ((6*z 0*z 14 +
      -7*z 0*z 15) +
      (-2*h*z 0*z 16 +
      (6)/(h-1)*z 1*z 7))) +
      (((4)/(h-1)*z 1*z 11 +
      ((2-2*h)/(s)*z 1*z 12 +
      (2*h+2*s-2)/(s)*z 2*z 8)) +
      (((-h^(2:ℕ)-2*h*s-2*s+1)/(2*s)*z 2*z 13 +
      (1-h)/(s)*z 3*z 5) +
      ((-2)/(h-1)*z 4*z 8 +
      (2)/(h-1)*z 4*z 9)))) +
      ((((h^(3:ℕ)-2*h^(2:ℕ)+2*h*s+h)/(2*s*(h-1))*z 4*z 13 +
      ((-3*h^(2:ℕ)-2*h*s+4*h-4*s-1)/(s*(h-1))*z 5*z 7 +
      (-3*h^(2:ℕ)-2*h*s+4*h-2*s-1)/(s*(h-1))*z 5*z 11)) +
      (((3*h-3)/(s)*z 5*z 12 +
      4*z 6*z 8) +
      (-9*z 6*z 9 +
      -2*h*z 6*z 13))) +
      ((6*z 8*z 10 +
      (4*z 8*z 14 +
      2*z 8*z 15)) +
      ((-h*z 8*z 16 +
      -11*z 9*z 10) +
      (z 9*z 14 +
      -h*z 13*z 14)))))

theorem readT1_0 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 1 0) =
      T1_0 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_4 spec e,readB0_26 spec e,readB1_9 spec e,readB1_17 spec e,readCq0_1 spec e,readCq0_5 spec e]
  simp only [B0_4,B0_26,B1_9,B1_17,T1_0,Cq0_1,Cq0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
