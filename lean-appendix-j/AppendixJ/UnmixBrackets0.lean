import AppendixJ.QuadPass
import AppendixJ.UnmixDomain

/-! Quadratic part of the bracket velocity in direction 0. -/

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

def Y0_0 (h _s : ℂ) (z : V) : ℂ :=
      ((2*z 0*z 1 +
      z 0*z 5) +
      (-z 1*z 8 +
      (h*z 3*z 6 +
      z 5*z 8)))

theorem readY0_0 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 0) =
      Y0_0 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_1 (h s : ℂ) (z : V) : ℂ :=
      ((z 1*z 1 +
      ((3*h-3)/(4*h)*z 2*z 2 +
      (1)/(2)*z 2*z 4)) +
      (((s)/(h+s-1)*z 3*z 7 +
      (-h-s)/(4*(h+s-1))*z 4*z 4) +
      ((-s)/(2*(h+s-1))*z 4*z 6 +
      (h*s-s)/(4*(h+s-1))*z 6*z 6)))

theorem readY0_1 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 1) =
      Y0_1 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_2 (h _s : ℂ) (z : V) : ℂ :=
      ((2*h*z 0*z 3 +
      2*h*z 1*z 6) +
      (2*z 2*z 5 +
      2*h*z 3*z 8))

theorem readY0_2 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 2) =
      Y0_2 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_3 (_h _s : ℂ) (z : V) : ℂ :=
      (z 0*z 4 +
      (z 1*z 3 +
      2*z 3*z 5))

theorem readY0_3 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 3) =
      Y0_3 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_4 (h _s : ℂ) (z : V) : ℂ :=
      (((2-2*h)*z 0*z 3 +
      2*z 1*z 4) +
      ((2-2*h)*z 1*z 6 +
      (2-2*h)*z 3*z 8))

theorem readY0_4 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 4) =
      Y0_4 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_4]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_5 (h s : ℂ) (z : V) : ℂ :=
      (((s)/(h-1)*z 0*z 8 +
      ((-h^(2:ℕ)+2*h+s-1)/(4*h*(h-1))*z 2*z 2 +
      (1)/(2)*z 2*z 4)) +
      (((-s)/(2*(h-1))*z 2*z 6 +
      (3*h)/(4*(h-1))*z 4*z 4) +
      (z 5*z 5 +
      (h*s)/(4*(h-1))*z 6*z 6)))

theorem readY0_5 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 5) =
      Y0_5 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_6 (_h _s : ℂ) (z : V) : ℂ :=
      (2*z 1*z 6 +
      2*z 5*z 6)

theorem readY0_6 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 6) =
      Y0_6 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_6]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_7 (_h _s : ℂ) (z : V) : ℂ :=
      ((-z 0*z 4 +
      -z 1*z 3) +
      (z 4*z 8 +
      z 5*z 7))

theorem readY0_7 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 7) =
      Y0_7 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_7]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y0_8 (h _s : ℂ) (z : V) : ℂ :=
      ((z 0*z 5 +
      z 2*z 7) +
      (h*z 3*z 6 +
      z 5*z 8))

theorem readY0_8 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 0 8) =
      Y0_8 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_8]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
