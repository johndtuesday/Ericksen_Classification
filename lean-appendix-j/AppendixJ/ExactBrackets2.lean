import AppendixJ.QuadPass
import AppendixJ.ExactDomain

/-! Quadratic part of the bracket velocity in direction 2. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

def Y2_0 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY2_0 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 0) =
      Y2_0 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_0]

def Y2_1 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY2_1 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 1) =
      Y2_1 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_1]

def Y2_2 (_a _r : ℂ) (z : V) : ℂ :=
      (-2*z 2*z 3 +
      -2*z 2*z 7)

theorem readY2_2 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 2) =
      Y2_2 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y2_3 (a r : ℂ) (z : V) : ℂ :=
      (((a^(2:ℕ)+1)/(a^(2:ℕ))*z 0*z 8 +
      ((a^(2:ℕ)+1)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (-a^(2:ℕ)-1)/(2*a^(2:ℕ))*z 2*z 6)) +
      ((-z 3*z 3 +
      (3*a^(2:ℕ))/(4*r)*z 4*z 4) +
      ((-1)/(2)*z 4*z 6 +
      (a^(4:ℕ)+a^(2:ℕ)+r)/(4*a^(4:ℕ))*z 6*z 6)))

theorem readY2_3 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 3) =
      Y2_3 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y2_4 (a r : ℂ) (z : V) : ℂ :=
      ((2*r)/(a^(2:ℕ))*z 3*z 6 +
      -2*z 4*z 7)

theorem readY2_4 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 4) =
      Y2_4 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_4]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y2_5 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY2_5 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 5) =
      Y2_5 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_5]

def Y2_6 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY2_6 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 6) =
      Y2_6 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_6]

def Y2_7 (a r : ℂ) (z : V) : ℂ :=
      (((-a^(2:ℕ)-1)*z 1*z 5 +
      ((a^(2:ℕ)*r+r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (a^(2:ℕ)+1)/(2)*z 2*z 4)) +
      (((a^(4:ℕ)+a^(2:ℕ)*r+r)/(4*r)*z 4*z 4 +
      (-1)/(2)*z 4*z 6) +
      ((3*r)/(4*a^(2:ℕ))*z 6*z 6 +
      -z 7*z 7)))

theorem readY2_7 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 7) =
      Y2_7 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_7]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y2_8 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY2_8 (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 8) =
      Y2_8 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y2_8]

end
end Ericksen.AppendixJ.Exact
