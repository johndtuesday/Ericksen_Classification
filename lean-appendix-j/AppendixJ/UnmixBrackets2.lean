import AppendixJ.QuadPass
import AppendixJ.UnmixDomain

/-! Quadratic part of the bracket velocity in direction 2. -/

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

def Y2_0 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY2_0 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 0) =
      Y2_0 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_0]

def Y2_1 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY2_1 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 1) =
      Y2_1 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_1]

def Y2_2 (_h _s : ℂ) (z : V) : ℂ :=
      (-2*z 2*z 3 +
      -2*z 2*z 7)

theorem readY2_2 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 2) =
      Y2_2 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y2_3 (h s : ℂ) (z : V) : ℂ :=
      (((h+s-1)/(h-1)*z 0*z 8 +
      ((h+s-1)/(4*h*(h-1))*z 2*z 2 +
      (-h-s+1)/(2*(h-1))*z 2*z 6)) +
      ((-z 3*z 3 +
      (3)/(4*(h-1))*z 4*z 4) +
      ((-1)/(2)*z 4*z 6 +
      (h*s+h-1)/(4*(h-1))*z 6*z 6)))

theorem readY2_3 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 3) =
      Y2_3 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_3]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y2_4 (h _s : ℂ) (z : V) : ℂ :=
      ((2*h-2)*z 3*z 6 +
      -2*z 4*z 7)

theorem readY2_4 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 4) =
      Y2_4 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_4]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y2_5 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY2_5 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 5) =
      Y2_5 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_5]

def Y2_6 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY2_6 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 6) =
      Y2_6 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_6]

def Y2_7 (h s : ℂ) (z : V) : ℂ :=
      (((-h-s+1)/(s)*z 1*z 5 +
      ((h^(2:ℕ)+h*s-2*h-s+1)/(4*h*s)*z 2*z 2 +
      (h+s-1)/(2*s)*z 2*z 4)) +
      (((h+s)/(4*s)*z 4*z 4 +
      (-1)/(2)*z 4*z 6) +
      ((3*h-3)/(4)*z 6*z 6 +
      -z 7*z 7)))

theorem readY2_7 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 7) =
      Y2_7 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_7]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

def Y2_8 (_h _s : ℂ) (_z : V) : ℂ :=
      0

omit spec e in
theorem readY2_8 (z : V) :
    quad 0 z (labelJet (metric s u) bx qx 2 8) =
      Y2_8 h s z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_8]

end
end Ericksen.AppendixJ.Unmixed
