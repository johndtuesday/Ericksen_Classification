import AppendixJ.UnmixPolar
import AppendixJ.UnmixForce11
import AppendixJ.UnmixForce12
import AppendixJ.UnmixForce16
import AppendixJ.UnmixForce25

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

def E2_1 (h _s : ℂ) (z : V) : ℂ :=
      (((-z 1*z 13 +
      (-2)/(h)*z 2*z 12) +
      (-3*z 3*z 6 +
      (-4*z 3*z 10 +
      -z 3*z 14))) +
      (((-1)/(h-1)*z 4*z 7 +
      (-1)/(h-1)*z 4*z 11) +
      (-2*z 6*z 7 +
      (-z 6*z 11 +
      -2*z 7*z 10))))

theorem readE2_1 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 2 1) =
      E2_1 h s z := by
  simp [second,restore,zeroTail,readR11 spec e,smul_eq_mul,
    R11,E2_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E2_2 (h s : ℂ) (z : V) : ℂ :=
      (((((1-h)*z 0*z 13 +
      (2*h+2*s-2)/(s)*z 1*z 5) +
      ((-h^(2:ℕ)-h*s+2*h+s-1)/(4*h*s)*z 2*z 2 +
      (-h-s+1)/(2*s)*z 2*z 4)) +
      ((-2*z 3*z 7 +
      -2*z 3*z 11) +
      ((-h-s)/(4*s)*z 4*z 4 +
      (1)/(2)*z 4*z 6))) +
      (((-3*z 4*z 10 +
      2*z 4*z 14) +
      ((-h-s+1)/(s)*z 5*z 5 +
      (15-15*h)/(4)*z 6*z 6)) +
      (((1-h)*z 6*z 10 +
      -2*z 7*z 11) +
      (z 7*z 12 +
      (h-1)*z 8*z 13))))

theorem readE2_2 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 2 2) =
      E2_2 h s z := by
  simp [second,restore,zeroTail,readR16 spec e,smul_eq_mul,
    R16,E2_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E2_3 (h s : ℂ) (z : V) : ℂ :=
      (((((h+s-1)/(h-1)*z 0*z 8 +
      (h^(2:ℕ)+h*s-h)/(2*(h-1))*z 0*z 13) +
      ((-2*h-2*s+2)/(s)*z 1*z 5 +
      ((h^(3:ℕ)+h^(2:ℕ)*s-3*h^(2:ℕ)-3*h*s+3*h-s^(2:ℕ)+2*s-1)/(4*h*s*(h-1))*z 2*z 2 +
      (h+s-1)/(2*s)*z 2*z 4))) +
      (((h+s-1)/(2*(h-1))*z 2*z 6 +
      ((h+s-1)/(h-1)*z 2*z 10 +
      -2*z 3*z 3)) +
      (2*z 3*z 7 +
      (-2*z 3*z 11 +
      -5*z 3*z 12)))) +
      ((((h^(2:ℕ)+h*s-h+8*s)/(4*s*(h-1))*z 4*z 4 +
      (-6*z 4*z 6 +
      -2*z 4*z 10)) +
      (-2*z 4*z 14 +
      ((h+s-1)/(s)*z 5*z 5 +
      (15*h^(2:ℕ)-h*s-31*h+16)/(4*(h-1))*z 6*z 6))) +
      (((h^(2:ℕ)-h*s-3*h+2)/(h-1)*z 6*z 10 +
      (2*z 7*z 11 +
      -z 7*z 12)) +
      ((-h-s+1)/(h-1)*z 8*z 8 +
      ((h+s-1)/(h-1)*z 8*z 9 +
      (-h^(2:ℕ)+h*s+3*h-2)/(2*(h-1))*z 8*z 13)))))

theorem readE2_3 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 2 3) =
      E2_3 h s z := by
  simp [second,restore,zeroTail,readR12 spec e,readR16 spec e,smul_eq_mul,
    R12,R16,E2_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def E2_5 (h s : ℂ) (z : V) : ℂ :=
      (((((-h-s+1)/(s)*z 0*z 5 +
      (2*h+2*s-2)/(s)*z 1*z 8) +
      ((-h^(2:ℕ)-h*s+h)/(2*s)*z 1*z 13 +
      (h+s-1)/(s)*z 2*z 3)) +
      (((h+s-1)/(s)*z 2*z 7 +
      (h+s-1)/(s)*z 2*z 11) +
      ((-2)/(h)*z 2*z 12 +
      ((-h^(2:ℕ)-h*s+h-2*s)/(s)*z 3*z 6 +
      -4*z 3*z 10)))) +
      (((-z 3*z 14 +
      (h^(2:ℕ)+h*s-h-2*s)/(s*(h-1))*z 4*z 7) +
      ((h^(2:ℕ)+h*s-h-2*s)/(s*(h-1))*z 4*z 11 +
      (2*h+2*s-2)/(s)*z 5*z 8)) +
      (((-h-s+1)/(s)*z 5*z 9 +
      4*z 6*z 7) +
      (4*z 6*z 11 +
      (2*z 7*z 10 +
      -5*z 7*z 14)))))

theorem readE2_5 (z : V) :
    quad 0 z (second (metric s u) bx qx tx 2 5) =
      E2_5 h s z := by
  simp [second,restore,zeroTail,readR11 spec e,readR25 spec e,smul_eq_mul,
    R11,R25,E2_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
