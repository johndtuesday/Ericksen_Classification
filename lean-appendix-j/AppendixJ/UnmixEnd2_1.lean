import AppendixJ.UnmixTop0_11
import AppendixJ.UnmixTop0_25
import AppendixJ.UnmixTop2_17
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

def T2_1 (h s : ℂ) (z : V) : ℂ :=
      (((((-4*h-4*s+4)/(h*s)*z 0*z 5 +
      ((12*h+12*s-12)/(h*s)*z 1*z 8 +
      (-4*h-4*s+4)/(s)*z 1*z 13)) +
      (((4*h+4*s-4)/(h*s)*z 2*z 3 +
      (4*h+4*s-4)/(h*s)*z 2*z 7) +
      ((4*h+4*s-4)/(h*s)*z 2*z 11 +
      (-4*h^(2:ℕ)-4*h*s+4*h-16*s)/(h*s)*z 3*z 6))) +
      (((-28)/(h)*z 3*z 10 +
      ((16)/(h)*z 3*z 14 +
      (-8)/(h)*z 3*z 15)) +
      ((-9*z 3*z 16 +
      (4*h^(2:ℕ)+4*h*s-4*h-12*s)/(h*s*(h-1))*z 4*z 7) +
      ((4*h^(2:ℕ)+4*h*s-4*h-12*s)/(h*s*(h-1))*z 4*z 11 +
      (4*h-4)/(h*s)*z 4*z 12)))) +
      ((((4*h+4*s-4)/(h*s)*z 5*z 8 +
      ((-8*h-8*s+8)/(h*s)*z 5*z 9 +
      (5*h^(2:ℕ)+3*h*s-7*h+2*s+2)/(h*s)*z 5*z 13)) +
      (((32)/(h)*z 6*z 7 +
      (28)/(h)*z 6*z 11) +
      ((-12)/(h)*z 6*z 12 +
      (16)/(h)*z 7*z 10))) +
      (((-4)/(h)*z 7*z 14 +
      ((4)/(h)*z 7*z 15 +
      -3*z 7*z 16)) +
      (((-4)/(h)*z 10*z 11 +
      (-20)/(h)*z 10*z 12) +
      ((8)/(h)*z 11*z 14 +
      (-8)/(h)*z 12*z 14)))))

theorem readT2_1 (z : V) :
    quad 0 z (lastField (metric s u) bx qx tx 2 1) =
      T2_1 h s z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_11 spec e,readB0_25 spec e,readB2_17 spec e,readCq1_5 spec e]
  simp only [B0_11,B0_25,B2_17,T2_1,Cq1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
