import AppendixJ.UnmixTop0_12
import AppendixJ.UnmixTop0_16
import AppendixJ.UnmixTop2_14
import AppendixJ.UnmixTransport1_3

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

def H37 (h s : ℂ) (z : V) : ℂ :=
      ((((((-2*h-2*s+2)/(h-1)*z 0*z 8 +
      (-3*h^(2:ℕ)-3*h*s+3*h)/(h-1)*z 0*z 13) +
      ((6*h+6*s-6)/(s)*z 1*z 5 +
      (-h^(3:ℕ)-h^(2:ℕ)*s+3*h^(2:ℕ)+3*h*s-3*h+s^(2:ℕ)-2*s+1)/(2*h*s*(h-1))*z 2*z 2)) +
      (((-h-s+1)/(s)*z 2*z 4 +
      (-h-s+1)/(h-1)*z 2*z 6) +
      ((-h-s+1)/(h-1)*z 2*z 10 +
      ((h+s-1)/(h-1)*z 2*z 14 +
      (-h-s+1)/(h-1)*z 2*z 15)))) +
      ((((-h*s-h-s+1)/(2*(h-1))*z 2*z 16 +
      10*z 3*z 3) +
      (-6*z 3*z 7 +
      14*z 3*z 11)) +
      ((8*z 3*z 12 +
      (-h^(2:ℕ)-h*s+h-20*s)/(2*s*(h-1))*z 4*z 4) +
      (38*z 4*z 6 +
      (16*z 4*z 10 +
      2*z 4*z 15))))) +
      (((((9*h)/(2)*z 4*z 16 +
      (-4*h-4*s+4)/(s)*z 5*z 5) +
      ((-63*h^(2:ℕ)+h*s+127*h-64)/(2*(h-1))*z 6*z 6 +
      (-23*h^(2:ℕ)+h*s+47*h-24)/(h-1)*z 6*z 10)) +
      (((-3*h^(2:ℕ)-h*s+5*h-2)/(h-1)*z 6*z 14 +
      (-h^(2:ℕ)+h*s+3*h-2)/(h-1)*z 6*z 15) +
      ((-h^(3:ℕ)+h^(2:ℕ)*s+3*h^(2:ℕ)+h*s-2*h)/(2*(h-1))*z 6*z 16 +
      (-6*z 7*z 11 +
      -2*z 7*z 12)))) +
      ((((2*h+2*s-2)/(h-1)*z 8*z 8 +
      (-4*h-4*s+4)/(h-1)*z 8*z 9) +
      ((h^(2:ℕ)-2*h-s+1)/(h-1)*z 8*z 13 +
      ((-h^(2:ℕ)-h*s+h)/(h-1)*z 9*z 13 +
      (-6*h^(2:ℕ)-2*h*s+10*h-4)/(h-1)*z 10*z 10))) +
      (((-4*h^(2:ℕ)+8*h+2*s-4)/(h-1)*z 10*z 14 +
      4*z 11*z 11) +
      (6*z 11*z 12 +
      (8*z 12*z 12 +
      (4*h^(2:ℕ)-h*s-5*h)/(2)*z 13*z 13))))))

theorem readH37 (z : V) :
    quad 0 z (condition s u 37) =
      H37 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_12 spec e,readB0_16 spec e,readB2_14 spec e,readCq1_3 spec e]
  simp only [B0_12,B0_16,B2_14,H37,Cq1_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
