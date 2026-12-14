import AppendixJ.TransBracket1
import AppendixJ.TransBracket2
import AppendixJ.TransBracket3
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity4
import AppendixJ.TransVelocity5
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7
import AppendixJ.TransVelocity8

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def f2 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*m*a*z 7*z 8 - 2*p*a*z 7*z 8 - 4*m*z 1*z 3 - 8*m*z 1*z 7 - 8*m*z 1*z 11 + 2*m*z 3*z 5 + 2*m*z 4*z 9
    + m*z 4*z 13 + 4*m*z 5*z 7 - 2*m*z 5*z 11 - 8*a*(m⁻¹)*z 0*z 3 - 4*a*(m⁻¹)*z 0*z 7 - 4*a*(m⁻¹)*z 1*z
    6 - 4*a*(m⁻¹)*z 3*z 8 - 2*a*(m⁻¹)*z 5*z 6 - 2*a*(m⁻¹)*z 7*z 8 - 8*a*z 0*z 3 - 4*a*z 0*z 7 - 4*a*z
    1*z 6 - 4*a*z 3*z 8 - 2*a*z 5*z 6 - 2*a*z 7*z 8 + 2*(m⁻¹)*(p⁻¹)*z 3*z 5 - 4*(m⁻¹)*z 0*z 6 -
    8*(m⁻¹)*z 0*z 10 + (m⁻¹)*z 4*z 13 + 2*(m⁻¹)*z 6*z 8 - 2*(m⁻¹)*z 6*z 9 + 2*(m⁻¹)*z 8*z 10 + 2*(p⁻¹)*z
    3*z 5 - 4*z 0*z 6 - 8*z 0*z 10 - 4*z 1*z 3 - 8*z 1*z 7 - 8*z 1*z 11 + 2*z 3*z 5 + 2*z 4*z 9 + 2*z
    4*z 13 + 4*z 5*z 7 - 2*z 5*z 11 + 2*z 6*z 8 - 2*z 6*z 9 + 2*z 8*z 10

theorem read_f2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 2) = f2 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient6 d, coefficient18 d, coefficient19 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_7 d a,
    read_b0_8 d a, read_b1_0 d a, read_b1_2 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a,
    read_b1_8 d a, read_b2_2 d a, read_l0_0 d a, read_l0_1 d a, read_l0_2 d a, read_l0_4 d a,
    read_l0_5 d a, read_l0_7 d a, read_l0_8 d a, read_l1_0 d a, read_l1_1 d a, read_l1_2 d a,
    read_l1_3 d a, read_l1_5 d a, read_l1_6 d a, read_l1_8 d a]
  try simp only [b0_0, b0_1, b0_2, b0_4, b0_5, b0_7, b0_8, b1_0, b1_2, b1_3, b1_5, b1_6, b1_8, b2_2, l0_0, l0_1,
    l0_2, l0_4, l0_5, l0_7, l0_8, l1_0, l1_1, l1_2, l1_3, l1_5, l1_6, l1_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient6 d,
    coefficient18 d, coefficient19 d]
  unfold f2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (-8*a*z 0*z 3 - 4*a*z 1*z 4 - 4*a*z 1*z 6 - 4*a*z 3*z 8 - 4*z 0*z 4 - 4*z 0*z 6 - 4*z 0*z 10 - 8*z 1*z 7
    - 4*z 1*z 11 + z 4*z 13 + 4*z 5*z 7) * unit0

def f4 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  8*a*(m⁻¹)*z 0*z 3 + 4*a*(m⁻¹)*z 0*z 7 + 4*a*(m⁻¹)*z 1*z 6 + 4*a*(m⁻¹)*z 3*z 8 + 2*a*(m⁻¹)*z 5*z 6 +
    2*a*(m⁻¹)*z 7*z 8 - 2*(m⁻¹)*(p⁻¹)*z 3*z 5 + 4*(m⁻¹)*z 0*z 6 + 8*(m⁻¹)*z 0*z 10 - (m⁻¹)*z 2*z 13 -
    2*(m⁻¹)*z 6*z 8 + 2*(m⁻¹)*z 6*z 9 - 2*(m⁻¹)*z 8*z 10 + 8*z 1*z 7 + 4*z 1*z 11 - 4*z 4*z 9 - 4*z 5*z
    7

theorem read_f4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 4) = f4 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient7 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b0_4 d a, read_b0_8 d a, read_b1_0 d a, read_b1_3 d a, read_b1_4 d a,
    read_b1_6 d a, read_b1_8 d a, read_b2_4 d a, read_l0_0 d a, read_l0_4 d a, read_l0_8 d a,
    read_l1_0 d a, read_l1_1 d a, read_l1_3 d a, read_l1_4 d a, read_l1_6 d a, read_l1_8 d a,
    read_l2_4 d a]
  try simp only [b0_0, b0_4, b0_8, b1_0, b1_3, b1_4, b1_6, b1_8, b2_4, l0_0, l0_4, l0_8, l1_0, l1_1, l1_3, l1_4,
    l1_6, l1_8, l2_4]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient7 d]
  unfold f4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (4*a*z 1*z 4 + 4*z 0*z 4 + 8*z 1*z 7 + 4*z 1*z 11 - 4*z 5*z 7) * unit0

def f6 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*m*a*z 7*z 8 - 4*m*z 1*z 3 - 8*m*z 1*z 7 - 8*m*z 1*z 11 + 2*m*z 3*z 5 + 2*m*z 4*z 9 + m*z 4*z 13 +
    4*m*z 5*z 7 - 2*m*z 5*z 11 - 8*a*z 0*z 3 - 8*a*z 1*z 6 - 4*a*z 3*z 8 - 4*a*z 5*z 6 - 2*(m⁻¹)*z 6*z
    13 - 8*z 0*z 6 - 4*z 0*z 10 - z 2*z 13 + z 4*z 13 + 4*z 6*z 8 - 4*z 6*z 9 - 2*z 6*z 13

theorem read_f6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 6) = f6 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient20 d, coefficient21 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b0_1 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_7 d a,
    read_b1_5 d a, read_b1_6 d a, read_l0_0 d a, read_l0_1 d a, read_l0_4 d a, read_l0_5 d a,
    read_l0_6 d a, read_l0_7 d a, read_l1_1 d a, read_l1_5 d a, read_l1_6 d a, read_l2_6 d a]
  try simp only [b0_0, b0_1, b0_4, b0_5, b0_6, b0_7, b1_5, b1_6, l0_0, l0_1, l0_4, l0_5, l0_6, l0_7, l1_1, l1_5,
    l1_6, l2_6]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient20 d,
    coefficient21 d]
  unfold f6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (-8*a*z 0*z 3 - 4*a*z 1*z 6 - 4*a*z 3*z 8 - 4*z 0*z 6 - 4*z 0*z 10 + z 4*z 13) * unit0

end
end Ericksen.AppendixJ.Transverse
