import AppendixJ.QuadPass
import AppendixJ.UnmixDomain

/-! Quadratic part of the bracket velocity in direction 1. -/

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

def Y1_0 (h s : ℂ) (z : V) : ℂ :=
      ((-z 0*z 0 +
      ((-3)/(4*h)*z 2*z 2 +
      (1)/(2)*z 2*z 6)) +
      (((1-h)/(h+s-1)*z 3*z 7 +
      (-1)/(4*(h+s-1))*z 4*z 4) +
      ((h-1)/(2*(h+s-1))*z 4*z 6 +
      (h*s+h-1)/(4*(h+s-1))*z 6*z 6)))

theorem readY1_0 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 0) =
      Y1_0 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_1 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY1_1 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 1) =
      Y1_1 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_1]

def Y1_2 (h _s : ℂ) (z : V) : ℂ :=
      (((2*h)/(h-1)*z 0*z 4 +
      (2*h)/(h-1)*z 1*z 7) +
      (2*z 2*z 8 +
      (-2*h)/(h-1)*z 5*z 7))

theorem readY1_2 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 2) =
      Y1_2 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_3 (_h _s : ℂ) (z : V) : ℂ :=
      ((z 0*z 7 +
      z 1*z 6) +
      (z 3*z 8 +
      z 5*z 6))

theorem readY1_3 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 3) =
      Y1_3 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_4 (_h _s : ℂ) (z : V) : ℂ :=
      (-2*z 0*z 4 +
      2*z 4*z 8)

theorem readY1_4 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 4) =
      Y1_4 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_4]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_5 (h _s : ℂ) (z : V) : ℂ :=
      ((-z 1*z 8 +
      -z 2*z 3) +
      (h*z 3*z 6 +
      z 5*z 8))

theorem readY1_5 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 5) =
      Y1_5 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_6 (h _s : ℂ) (z : V) : ℂ :=
      (((2)/(h-1)*z 0*z 4 +
      -2*z 0*z 6) +
      ((2)/(h-1)*z 1*z 7 +
      (-2)/(h-1)*z 5*z 7))

theorem readY1_6 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 6) =
      Y1_6 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_6]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_7 (_h _s : ℂ) (z : V) : ℂ :=
      (-z 0*z 7 +
      (-z 1*z 6 +
      2*z 7*z 8))

theorem readY1_7 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 7) =
      Y1_7 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_7]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y1_8 (h s : ℂ) (z : V) : ℂ :=
      (((1-h)/(s)*z 1*z 5 +
      ((h^(2:ℕ)-2*h-s+1)/(4*h*s)*z 2*z 2 +
      (h-1)/(2*s)*z 2*z 4)) +
      (((-1)/(2)*z 2*z 6 +
      (h)/(4*s)*z 4*z 4) +
      ((3*h)/(4)*z 6*z 6 +
      z 8*z 8)))

theorem readY1_8 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 1 8) =
      Y1_8 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_8]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
