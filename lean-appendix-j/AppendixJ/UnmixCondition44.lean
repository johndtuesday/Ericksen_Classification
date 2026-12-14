import AppendixJ.UnmixTop1_11
import AppendixJ.UnmixTop1_25
import AppendixJ.UnmixTop2_26
import AppendixJ.UnmixTransport2_5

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

def H44 (h s : ℂ) (z : V) : ℂ :=
      ((((((-2*h-2*s+2)/(s)*z 0*z 8 +
      (-h^(2:ℕ)-h*s+h)/(s)*z 0*z 13) +
      ((6*h^(2:ℕ)+6*h*s-12*h-6*s+6)/(s^(2:ℕ))*z 1*z 5 +
      (-h^(3:ℕ)-h^(2:ℕ)*s+3*h^(2:ℕ)+3*h*s-3*h+s^(2:ℕ)-2*s+1)/(2*h*s^(2:ℕ))*z 2*z 2)) +
      (((-h^(2:ℕ)-h*s+2*h+s-1)/(s^(2:ℕ))*z 2*z 4 +
      (-h-s+1)/(s)*z 2*z 6) +
      ((-h-s+1)/(s)*z 2*z 10 +
      ((-3*h^(2:ℕ)-3*h*s+3*h-2*s)/(h*s)*z 2*z 14 +
      (-h-s+1)/(s)*z 2*z 15)))) +
      ((((h^(2:ℕ)-2*h+s+1)/(2*s)*z 2*z 16 +
      (2*h-2)/(s)*z 3*z 3) +
      ((-4*h^(2:ℕ)-2*h*s+6*h-4*s-2)/(s*(h-1))*z 3*z 7 +
      ((-2*h*s-2*h-4*s+2)/(s*(h-1))*z 3*z 11 +
      (4*h-4)/(s)*z 3*z 12))) +
      (((-h^(2:ℕ)-h*s+h-4*s)/(2*s^(2:ℕ))*z 4*z 4 +
      (6*h-6)/(s)*z 4*z 6) +
      ((3*h^(2:ℕ)+h*s-5*h-2*s+2)/(s*(h-1))*z 4*z 10 +
      ((h^(2:ℕ)-h*s-3*h+2*s+2)/(s*(h-1))*z 4*z 14 +
      (-h^(2:ℕ)-h*s+h+2*s)/(s*(h-1))*z 4*z 15))))) +
      (((((h^(2:ℕ)-h)/(2*s)*z 4*z 16 +
      (-7*h^(2:ℕ)+h*s+15*h+4*s-8)/(2*s)*z 6*z 6) +
      ((-2*h^(2:ℕ)+4*h+12*s-2)/(s)*z 6*z 10 +
      -8*z 6*z 14)) +
      ((-4*z 6*z 15 +
      (5*h)/(2)*z 6*z 16) +
      ((-4*h^(2:ℕ)-4*h*s+4*h-4*s)/(s*(h-1))*z 7*z 7 +
      ((-8*h^(2:ℕ)-6*h*s+10*h-12*s-2)/(s*(h-1))*z 7*z 11 +
      (-6*h^(2:ℕ)+12*h+4*s-6)/(s*(h-1))*z 7*z 12)))) +
      ((((6*h+6*s-6)/(s)*z 8*z 8 +
      (-4*h-4*s+4)/(s)*z 8*z 9) +
      ((-2*h^(2:ℕ)-3*h*s+h+1)/(s)*z 8*z 13 +
      ((h^(2:ℕ)+h*s-h)/(s)*z 9*z 13 +
      6*z 10*z 10))) +
      ((-6*z 10*z 14 +
      (-2*h^(2:ℕ)-2*h*s+2*h-8*s)/(s*(h-1))*z 11*z 11) +
      ((-2*h^(2:ℕ)+4*h+4*s-2)/(s*(h-1))*z 11*z 12 +
      ((h^(3:ℕ)-2*h^(2:ℕ)+4*h*s+h)/(2*s)*z 13*z 13 +
      8*z 14*z 14))))))

theorem readH44 (z : V) :
    quad 0 z (condition s u 44) =
      H44 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB1_11 spec e,readB1_25 spec e,readB2_26 spec e,readCq2_5 spec e]
  simp only [B1_11,B1_25,B2_26,H44,Cq2_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
