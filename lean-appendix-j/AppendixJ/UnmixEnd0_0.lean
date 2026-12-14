import AppendixJ.UnmixTop0_7
import AppendixJ.UnmixTop0_9
import AppendixJ.UnmixTop0_17
import AppendixJ.UnmixTop1_2
import AppendixJ.UnmixTop1_4
import AppendixJ.UnmixTransport0_2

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

def T0_0 (h s : ℂ) (z : V) : ℂ :=
      (((z 0*z 3 +
      (2*z 0*z 11 +
      2*z 1*z 10)) +
      ((3*z 1*z 15 +
      (h+s-1)/(s)*z 2*z 5) +
      (z 3*z 8 +
      3*z 3*z 9))) +
      ((((-h)/(2)*z 3*z 13 +
      (1-h)/(s)*z 4*z 5) +
      (-z 5*z 6 +
      -z 5*z 10)) +
      ((z 5*z 15 +
      h*z 7*z 13) +
      (3*z 9*z 11 +
      h*z 11*z 13))))

theorem readT0_0 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 0 0) =
      T0_0 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_7 spec e,readB0_9 spec e,readB0_17 spec e,readB1_2 spec e,readB1_4 spec e,readCq0_2 spec e]
  simp only [B0_7,B0_9,B0_17,B1_2,B1_4,T0_0,Cq0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
