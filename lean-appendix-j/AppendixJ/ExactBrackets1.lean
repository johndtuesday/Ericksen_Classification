import AppendixJ.QuadPass
import AppendixJ.ExactDomain

/-! Quadratic part of the bracket velocity in direction 1. -/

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

def Y1_0 (a r : ℂ) (z : V) : ℂ :=
      ((-z 0*z 0 +
      ((-3*a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (1)/(2)*z 2*z 6)) +
      (((-a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 7 +
      (-a^(4:ℕ))/(4*r*(a^(2:ℕ)+1))*z 4*z 4) +
      ((a^(2:ℕ))/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      (a^(4:ℕ)+a^(2:ℕ)+r)/(4*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6)))

theorem readY1_0 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 0) =
      Y1_0 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_0]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_1 (_a _r : ℂ) (_z : V) : ℂ :=
      0

omit c hr in
theorem readY1_1 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 1) =
      Y1_1 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_1]

def Y1_2 (a r : ℂ) (z : V) : ℂ :=
      (((2*a^(2:ℕ)+2*r)/(r)*z 0*z 4 +
      (2*a^(2:ℕ)+2*r)/(r)*z 1*z 7) +
      (2*z 2*z 8 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 5*z 7))

theorem readY1_2 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 2) =
      Y1_2 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_3 (_a _r : ℂ) (z : V) : ℂ :=
      ((z 0*z 7 +
      z 1*z 6) +
      (z 3*z 8 +
      z 5*z 6))

theorem readY1_3 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 3) =
      Y1_3 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_4 (_a _r : ℂ) (z : V) : ℂ :=
      (-2*z 0*z 4 +
      2*z 4*z 8)

theorem readY1_4 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 4) =
      Y1_4 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_4]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_5 (a r : ℂ) (z : V) : ℂ :=
      ((-z 1*z 8 +
      -z 2*z 3) +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 3*z 6 +
      z 5*z 8))

theorem readY1_5 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 5) =
      Y1_5 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_5]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_6 (a r : ℂ) (z : V) : ℂ :=
      (((2*a^(2:ℕ))/(r)*z 0*z 4 +
      -2*z 0*z 6) +
      ((2*a^(2:ℕ))/(r)*z 1*z 7 +
      (-2*a^(2:ℕ))/(r)*z 5*z 7))

theorem readY1_6 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 6) =
      Y1_6 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_6]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_7 (_a _r : ℂ) (z : V) : ℂ :=
      (-z 0*z 7 +
      (-z 1*z 6 +
      2*z 7*z 8))

theorem readY1_7 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 7) =
      Y1_7 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_7]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def Y1_8 (a r : ℂ) (z : V) : ℂ :=
      ((-a^(2:ℕ)*z 1*z 5 +
      ((a^(2:ℕ)*r-a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (a^(2:ℕ))/(2)*z 2*z 4)) +
      (((-1)/(2)*z 2*z 6 +
      (a^(4:ℕ)+a^(2:ℕ)*r)/(4*r)*z 4*z 4) +
      ((3*a^(2:ℕ)+3*r)/(4*a^(2:ℕ))*z 6*z 6 +
      z 8*z 8)))

theorem readY1_8 (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 8) =
      Y1_8 a r z := by
  rw [quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,Y1_8]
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
