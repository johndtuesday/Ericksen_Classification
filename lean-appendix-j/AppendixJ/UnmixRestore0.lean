import AppendixJ.UnmixPolar
import AppendixJ.UnmixForce1
import AppendixJ.UnmixForce2
import AppendixJ.UnmixForce4
import AppendixJ.UnmixForce5
import AppendixJ.UnmixForce9
import AppendixJ.UnmixForce14
import AppendixJ.UnmixForce17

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

def E0_0 (h s : ℂ) (z : V) : ℂ :=
      (((2*z 0*z 1 +
      (3*z 1*z 9 +
      3*z 2*z 7)) +
      (4*z 2*z 11 +
      ((-s)/(h+s-1)*z 3*z 6 +
      (-s)/(h+s-1)*z 3*z 10))) +
      (((s)/(h+s-1)*z 3*z 14 +
      ((h+s)/(h+s-1)*z 4*z 7 +
      (h+s)/(h+s-1)*z 4*z 11)) +
      ((2*s)/(h+s-1)*z 6*z 7 +
      ((s)/(h+s-1)*z 6*z 11 +
      (s)/(h+s-1)*z 7*z 10))))

theorem readE0_0 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 0) =
      E0_0 h s z := by
  simp [second,restore,zeroTail,readR1 spec e,smul_eq_mul,
    R1,E0_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E0_1 (h _s : ℂ) (z : V) : ℂ :=
      (((2*z 0*z 3 +
      (2*z 0*z 11 +
      z 0*z 12)) +
      (2*z 1*z 10 +
      (-z 1*z 14 +
      -z 3*z 8))) +
      ((z 3*z 9 +
      ((3*h)/(2)*z 3*z 13 +
      2*z 5*z 10)) +
      (z 5*z 14 +
      (-z 8*z 11 +
      z 8*z 12))))

theorem readE0_1 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 1) =
      E0_1 h s z := by
  simp [second,restore,zeroTail,readR9 spec e,smul_eq_mul,
    R9,E0_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E0_2 (h _s : ℂ) (z : V) : ℂ :=
      ((2*z 1*z 3 +
      (2*z 1*z 11 +
      (h-1)/(2)*z 2*z 13)) +
      ((-z 3*z 5 +
      z 4*z 9) +
      ((-h)/(2)*z 4*z 13 +
      z 5*z 11)))

theorem readE0_2 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 2) =
      E0_2 h s z := by
  simp [second,restore,zeroTail,readR2 spec e,readR4 spec e,smul_eq_mul,
    R2,R4,E0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E0_3 (h s : ℂ) (z : V) : ℂ :=
      (((s)/(h-1)*z 0*z 14 +
      ((h^(2:ℕ)-2*h-s+1)/(2*(h-1))*z 2*z 13 +
      -z 4*z 8)) +
      ((2*h*z 4*z 13 +
      3*z 5*z 12) +
      ((h*s)/(2*(h-1))*z 6*z 13 +
      (s)/(h-1)*z 8*z 10)))

theorem readE0_3 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 3) =
      E0_3 h s z := by
  simp [second,restore,zeroTail,readR14 spec e,smul_eq_mul,
    R14,E0_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E0_4 (h _s : ℂ) (z : V) : ℂ :=
      (((2*z 1*z 13 +
      (4)/(h)*z 2*z 12) +
      (2*z 3*z 6 +
      4*z 3*z 10)) +
      (((2)/(h-1)*z 4*z 7 +
      (2)/(h-1)*z 4*z 11) +
      (z 5*z 13 +
      (-2*z 6*z 11 +
      -2*z 6*z 12))))

theorem readE0_4 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 4) =
      E0_4 h s z := by
  simp [second,restore,zeroTail,readR5 spec e,smul_eq_mul,
    R5,E0_4]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E0_5 (h s : ℂ) (z : V) : ℂ :=
      ((z 0*z 12 +
      ((-h-s+1)/(s)*z 2*z 5 +
      (3*h)/(2)*z 3*z 13)) +
      (((1-h)/(s)*z 4*z 5 +
      z 5*z 10) +
      (2*z 5*z 14 +
      z 8*z 12)))

theorem readE0_5 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 0 5) =
      E0_5 h s z := by
  simp [second,restore,zeroTail,readR17 spec e,smul_eq_mul,
    R17,E0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
