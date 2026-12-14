import AppendixJ.UnmixTop0_2
import AppendixJ.UnmixTop0_4
import AppendixJ.UnmixTop0_6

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

def H0 (h _s : ℂ) (z : V) : ℂ :=
      (((((8)/(h-1)*z 0*z 4 +
      -44*z 0*z 6) +
      (-16*z 0*z 10 +
      4*z 0*z 14)) +
      ((-4*z 0*z 15 +
      -2*h*z 0*z 16) +
      ((-24)/(h-1)*z 1*z 7 +
      ((-16)/(h-1)*z 1*z 11 +
      -2*z 2*z 13)))) +
      ((((-4)/(h-1)*z 4*z 8 +
      (16)/(h-1)*z 4*z 9) +
      ((2*h)/(h-1)*z 4*z 13 +
      ((-8)/(h-1)*z 5*z 11 +
      20*z 6*z 8))) +
      ((-36*z 6*z 9 +
      -10*h*z 6*z 13) +
      (4*z 8*z 10 +
      (-12*z 9*z 10 +
      -2*h*z 10*z 13)))))

theorem readH0 (z : V) :
    quad 0 z (condition s u 0) =
      H0 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_2 spec e,readB0_4 spec e,readB0_6 spec e]
  simp only [B0_2,B0_4,B0_6,H0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
