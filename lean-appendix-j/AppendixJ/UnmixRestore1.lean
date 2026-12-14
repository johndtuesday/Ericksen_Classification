import AppendixJ.UnmixPolar
import AppendixJ.UnmixForce0
import AppendixJ.UnmixForce3
import AppendixJ.UnmixForce4
import AppendixJ.UnmixForce7
import AppendixJ.UnmixForce8
import AppendixJ.UnmixForce9
import AppendixJ.UnmixForce17
import AppendixJ.UnmixForce26

/-! Recover the six quadratic velocities of the first free derivatives. -/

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

def E1_0 (h s : ℂ) (z : V) : ℂ :=
      ((((-3*z 0*z 0 +
      (4*z 0*z 8 +
      -5*z 0*z 9)) +
      (-h*z 0*z 13 +
      ((2-2*h)/(s)*z 1*z 5 +
      (h^(2:ℕ)-2*h+8*s+1)/(4*h*s)*z 2*z 2))) +
      (((h-1)/(2*s)*z 2*z 4 +
      (-4*z 2*z 6 +
      -4*z 2*z 10)) +
      (2*z 2*z 14 +
      ((h-1)/(h+s-1)*z 3*z 3 +
      (2*h-2)/(h+s-1)*z 3*z 7)))) +
      ((((h-1)/(h+s-1)*z 3*z 11 +
      ((h^(2:ℕ)+h*s-h-s)/(4*s*(h+s-1))*z 4*z 4 +
      (3*h-3)/(2*(h+s-1))*z 4*z 6)) +
      ((h-1)/(h+s-1)*z 4*z 10 +
      ((h-1)/(s)*z 5*z 5 +
      (-h^(2:ℕ)+4*h*s+6*h-5)/(4*(h+s-1))*z 6*z 6))) +
      (((h^(2:ℕ)+2*h*s-1)/(h+s-1)*z 6*z 10 +
      ((2*h)/(h-1)*z 7*z 7 +
      (h^(2:ℕ)+2*h*s-1)/((h-1)*(h+s-1))*z 7*z 11)) +
      (((1-h)/(h+s-1)*z 7*z 12 +
      2*z 8*z 8) +
      (z 8*z 9 +
      -h*z 8*z 13)))))

theorem readE1_0 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 0) =
      E1_0 h s z := by
  simp [second,restore,zeroTail,readR0 spec e,readR8 spec e,smul_eq_mul,
    R0,R8,E1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E1_1 (h s : ℂ) (z : V) : ℂ :=
      (((-2*z 0*z 6 +
      -4*z 0*z 10) +
      ((-4)/(h-1)*z 1*z 7 +
      ((-2)/(h-1)*z 1*z 11 +
      (1)/(2)*z 2*z 13))) +
      (((h-1)/(s)*z 3*z 5 +
      ((2)/(h-1)*z 4*z 9 +
      (2)/(h-1)*z 5*z 7)) +
      (z 6*z 8 +
      (-z 6*z 9 +
      z 8*z 10))))

theorem readE1_1 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 1) =
      E1_1 h s z := by
  simp [second,restore,zeroTail,readR4 spec e,smul_eq_mul,
    R4,E1_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E1_2 (_h _s : ℂ) (z : V) : ℂ :=
      (2*z 1*z 6 +
      (z 7*z 9 +
      z 8*z 11))

theorem readE1_2 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 2) =
      E1_2 h s z := by
  simp [second,restore,zeroTail,readR7 spec e,readR9 spec e,readR17 spec e,smul_eq_mul,
    R7,R9,R17,E1_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E1_3 (h _s : ℂ) (z : V) : ℂ :=
      ((-z 1*z 14 +
      (h*z 3*z 13 +
      z 5*z 14)) +
      ((-z 7*z 8 +
      (h)/(2)*z 7*z 13) +
      (-z 8*z 11 +
      2*z 8*z 12)))

theorem readE1_3 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 3) =
      E1_3 h s z := by
  simp [second,restore,zeroTail,readR3 spec e,readR7 spec e,readR17 spec e,smul_eq_mul,
    R3,R7,R17,E1_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E1_4 (h _s : ℂ) (z : V) : ℂ :=
      (((-2*z 0*z 13 +
      (-4)/(h)*z 2*z 14) +
      ((-4)/(h-1)*z 3*z 7 +
      (-4)/(h-1)*z 3*z 11)) +
      ((-4*z 6*z 10 +
      (-4)/(h-1)*z 7*z 7) +
      ((-4)/(h-1)*z 7*z 11 +
      z 8*z 13)))

theorem readE1_4 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 4) =
      E1_4 h s z := by
  simp [second,restore,zeroTail,readR8 spec e,smul_eq_mul,
    R8,E1_4]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E1_5 (h s : ℂ) (z : V) : ℂ :=
      (((1-h)/(s)*z 1*z 12 +
      ((h^(2:ℕ)-2*h-s+1)/(2*s)*z 2*z 13 +
      (h^(2:ℕ)-h)/(2*s)*z 4*z 13)) +
      (((1-h)/(s)*z 5*z 7 +
      (1-h)/(s)*z 5*z 11) +
      (2*h*z 6*z 13 +
      3*z 8*z 14)))

theorem readE1_5 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 1 5) =
      E1_5 h s z := by
  simp [second,restore,zeroTail,readR26 spec e,smul_eq_mul,
    R26,E1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
