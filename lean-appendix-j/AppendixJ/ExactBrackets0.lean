import AppendixJ.QuadPass
import AppendixJ.ExactDomain

/-! Quadratic part of the bracket velocity in direction 0. -/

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

def Y0_0 (a r : ℂ) (z : V) : ℂ :=
      ((2*z 0*z 1 +
      z 0*z 5) +
      (-z 1*z 8 +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 3*z 6 +
      z 5*z 8)))

theorem readY0_0 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 0) =
      Y0_0 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_0]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_1 (a r : ℂ) (z : V) : ℂ :=
      ((z 1*z 1 +
      ((3*r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (1)/(2)*z 2*z 4)) +
      (((1)/(a^(2:ℕ)+1)*z 3*z 7 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-r)/(4*r*(a^(2:ℕ)+1))*z 4*z 4) +
      ((-1)/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      (r)/(4*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6)))

theorem readY0_1 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 1) =
      Y0_1 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_1]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_2 (a r : ℂ) (z : V) : ℂ :=
      (((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 0*z 3 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 1*z 6) +
      (2*z 2*z 5 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 3*z 8))

theorem readY0_2 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 2) =
      Y0_2 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_3 (_a _r : ℂ) (z : V) : ℂ :=
      (z 0*z 4 +
      (z 1*z 3 +
      2*z 3*z 5))

theorem readY0_3 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 3) =
      Y0_3 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_4 (a r : ℂ) (z : V) : ℂ :=
      (((-2*r)/(a^(2:ℕ))*z 0*z 3 +
      2*z 1*z 4) +
      ((-2*r)/(a^(2:ℕ))*z 1*z 6 +
      (-2*r)/(a^(2:ℕ))*z 3*z 8))

theorem readY0_4 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 4) =
      Y0_4 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_4]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_5 (a r : ℂ) (z : V) : ℂ :=
      (((1)/(a^(2:ℕ))*z 0*z 8 +
      ((1-r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (1)/(2)*z 2*z 4)) +
      (((-1)/(2*a^(2:ℕ))*z 2*z 6 +
      (3*a^(2:ℕ)+3*r)/(4*r)*z 4*z 4) +
      (z 5*z 5 +
      (a^(2:ℕ)+r)/(4*a^(4:ℕ))*z 6*z 6)))

theorem readY0_5 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 5) =
      Y0_5 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_5]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_6 (_a _r : ℂ) (z : V) : ℂ :=
      (2*z 1*z 6 +
      2*z 5*z 6)

theorem readY0_6 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 6) =
      Y0_6 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_6]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_7 (_a _r : ℂ) (z : V) : ℂ :=
      ((-z 0*z 4 +
      -z 1*z 3) +
      (z 4*z 8 +
      z 5*z 7))

theorem readY0_7 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 7) =
      Y0_7 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_7]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y0_8 (a r : ℂ) (z : V) : ℂ :=
      ((z 0*z 5 +
      z 2*z 7) +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 3*z 6 +
      z 5*z 8))

theorem readY0_8 (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 8) =
      Y0_8 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y0_8]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
