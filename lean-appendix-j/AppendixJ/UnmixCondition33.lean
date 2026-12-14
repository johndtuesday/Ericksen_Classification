import AppendixJ.UnmixTop0_0
import AppendixJ.UnmixTop0_8
import AppendixJ.UnmixTop1_1
import AppendixJ.UnmixTransport0_0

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

def H33 (h s : ℂ) (z : V) : ℂ :=
      (((((8*z 0*z 0 +
      -2*z 0*z 8) +
      (16*z 0*z 9 +
      (h*z 0*z 13 +
      (6-6*h)/(s)*z 1*z 5))) +
      (((h^(2:ℕ)-2*h+11*s+1)/(2*h*s)*z 2*z 2 +
      (h-1)/(s)*z 2*z 4) +
      (-11*z 2*z 6 +
      (-19*z 2*z 10 +
      7*z 2*z 14)))) +
      (((9*z 2*z 15 +
      h*z 2*z 16) +
      ((2*h-2)/(h+s-1)*z 3*z 3 +
      ((6*h^(2:ℕ)+2*h*s-10*h+4)/((h-1)*(h+s-1))*z 3*z 7 +
      (2*h)/(h-1)*z 3*z 11))) +
      (((4-4*h)/(h+s-1)*z 3*z 12 +
      (h)/(2*s)*z 4*z 4) +
      ((2-2*h)/(h+s-1)*z 4*z 6 +
      ((-2*h-s+1)/(h+s-1)*z 4*z 10 +
      (2*h+s-1)/(h+s-1)*z 4*z 14))))) +
      (((((s+1)/(h+s-1)*z 4*z 15 +
      (-h^(2:ℕ)+h)/(2*(h+s-1))*z 4*z 16) +
      ((4*h-4)/(s)*z 5*z 5 +
      ((23*h^(2:ℕ)+15*h*s-31*h-4*s+8)/(2*(h+s-1))*z 6*z 6 +
      (21*h^(2:ℕ)+16*h*s-26*h-5*s+5)/(h+s-1)*z 6*z 10))) +
      (((-3*h^(2:ℕ)-2*h*s+4*h+3*s-1)/(h+s-1)*z 6*z 14 +
      (-h^(2:ℕ)-2*h*s+s+1)/(h+s-1)*z 6*z 15) +
      ((-h^(3:ℕ)-2*h^(2:ℕ)*s+h)/(2*(h+s-1))*z 6*z 16 +
      ((12*h^(2:ℕ)+12*h*s-12*h+2*s)/((h-1)*(h+s-1))*z 7*z 7 +
      (18*h^(2:ℕ)+22*h*s-14*h+4*s-4)/((h-1)*(h+s-1))*z 7*z 11)))) +
      ((((6-6*h)/(h+s-1)*z 7*z 12 +
      10*z 8*z 8) +
      (-8*z 8*z 9 +
      (-7*h*z 8*z 13 +
      8*z 9*z 9))) +
      ((3*h*z 9*z 13 +
      ((10*h^(2:ℕ)+8*h*s-12*h-2*s+2)/(h+s-1)*z 10*z 10 +
      (-4*h^(2:ℕ)-4*h*s+4*h+2*s)/(h+s-1)*z 10*z 14)) +
      ((8*h^(2:ℕ)+10*h*s-6*h+2*s-2)/((h-1)*(h+s-1))*z 11*z 11 +
      ((2-2*h)/(h+s-1)*z 11*z 12 +
      h^(2:ℕ)*z 13*z 13))))))

theorem readH33 (z : V) :
    quad 0 z (condition s u 33) =
      H33 h s z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_0 spec e,readB0_8 spec e,readB1_1 spec e,readCq0_0 spec e]
  simp only [B0_0,B0_8,B1_1,H33,Cq0_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
