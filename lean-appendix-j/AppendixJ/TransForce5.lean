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

def f5 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  m*a*z 4^2 - m*z 4*z 7 - m*z 4*z 11 - 2*a*(m⁻¹)*z 3^2 + a*(m⁻¹)*z 4*z 6 - 2*a*z 3^2 + a*z 4^2 + a*z 4*z 6
    - (m⁻¹)*z 1*z 13 - (m⁻¹)*z 3*z 6 - 2*(m⁻¹)*z 3*z 10 - 1/2*(m⁻¹)*z 5*z 13 + (m⁻¹)*z 6*z 11 + (m⁻¹)*z
    6*z 12 - z 1*z 13 - 2*z 2*z 12 - z 3*z 6 - 2*z 3*z 10 - z 4*z 7 - z 4*z 11 - 1/2*z 5*z 13 + z 6*z 11
    + z 6*z 12

theorem read_f5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 5) = f5 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient8 d, coefficient9 d, coefficient10 d, coefficient11 d, coefficient12 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_1 d a, read_b0_2 d a, read_b0_3 d a, read_b0_5 d a, read_b0_6 d a, read_b0_8 d a,
    read_b1_0 d a, read_b1_2 d a, read_b1_4 d a, read_b1_5 d a, read_b1_6 d a, read_b1_8 d a,
    read_l0_1 d a, read_l0_2 d a, read_l0_3 d a, read_l0_5 d a, read_l0_6 d a, read_l0_8 d a,
    read_l1_0 d a, read_l1_2 d a, read_l1_4 d a, read_l1_5 d a, read_l1_6 d a, read_l1_8 d a,
    read_l2_5 d a]
  try simp only [b0_1, b0_2, b0_3, b0_5, b0_6, b0_8, b1_0, b1_2, b1_4, b1_5, b1_6, b1_8, l0_1, l0_2, l0_3, l0_5,
    l0_6, l0_8, l1_0, l1_2, l1_4, l1_5, l1_6, l1_8, l2_5]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d,
    coefficient8 d, coefficient9 d, coefficient10 d, coefficient11 d, coefficient12 d]
  unfold f5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-p*a*z 4*z 6 - p*z 6*z 7 - p*z 6*z 11) * unit0 +
    (-1/4*m*a*z 4^2 - 1/4*a*((m + 1)⁻¹)*z 2^2 + a*z 1*z 5 - 1/2*a*z 2*z 4 - 1/4*a*z 4^2 + z 0*z 5) * unit1 +
    (p*a*z 2*z 4 + p*z 2*z 7 + p*z 2*z 11 + a*z 2*z 4 + z 2*z 7 + z 2*z 11) * unit2

def f16 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  1/4*m*(p⁻¹)*z 4^2 + 3*a*(m⁻¹)*z 3*z 6 + 2*a*z 3*z 4 + a*z 4*z 7 + (m⁻¹)*z 0*z 13 + 15/4*(m⁻¹)*z 6^2 +
    (m⁻¹)*z 6*z 10 - (m⁻¹)*z 8*z 13 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - 2*(p⁻¹)*z 1*z 5 + 1/2*(p⁻¹)*z 2*z 4
    + 1/4*(p⁻¹)*z 4^2 + (p⁻¹)*z 5^2 + 1/4*((m + 1)⁻¹)*z 2^2 - 2*z 1*z 5 + 1/2*z 2*z 4 + 2*z 3*z 7 + 2*z
    3*z 11 + 1/4*z 4^2 - 1/2*z 4*z 6 + 3*z 4*z 10 - 2*z 4*z 14 + z 5^2 + 2*z 7*z 11 - z 7*z 12

theorem read_f16 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 16) = f16 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d, coefficient35 d, coefficient36 d, coefficient37 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_7 d a,
    read_b1_7 d a, read_b2_3 d a, read_b2_4 d a, read_b2_7 d a, read_l0_1 d a, read_l0_2 d a,
    read_l0_4 d a, read_l0_5 d a, read_l0_6 d a, read_l0_7 d a, read_l1_7 d a, read_l2_0 d a,
    read_l2_1 d a, read_l2_3 d a, read_l2_4 d a, read_l2_5 d a, read_l2_7 d a, read_l2_8 d a]
  try simp only [b0_1, b0_2, b0_4, b0_5, b0_6, b0_7, b1_7, b2_3, b2_4, b2_7, l0_1, l0_2, l0_4, l0_5, l0_6, l0_7,
    l1_7, l2_0, l2_1, l2_3, l2_4, l2_5, l2_7, l2_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient33 d,
    coefficient34 d, coefficient35 d, coefficient36 d, coefficient37 d]
  unfold f16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-a*(p⁻¹)*((m + 1)⁻¹)*z 2*z 3 - a*(p⁻¹)*z 3*z 4 - a*((m + 1)⁻¹)*z 2*z 3 - (p⁻¹)*((m + 1)⁻¹)*z 2*z 6 -
    (p⁻¹)*((m + 1)⁻¹)*z 2*z 10 - (p⁻¹)*z 4*z 6 - (p⁻¹)*z 4*z 10 - ((m + 1)⁻¹)*z 2*z 6 - ((m + 1)⁻¹)*z
    2*z 10) * unit0 +
    (-a*z 1*z 8 - 1/4*(m⁻¹)*z 6^2 + 1/4*((m + 1)⁻¹)*z 2^2 - z 0*z 8 - 1/4*z 2^2 + 1/2*z 2*z 6 - 1/4*z 6^2) * unit1 +
    (a*(m⁻¹)*(p⁻¹)*z 2*z 3 + a*(m⁻¹)*z 2*z 3 + (m⁻¹)*(p⁻¹)*z 2*z 6 + (m⁻¹)*(p⁻¹)*z 2*z 10 + (m⁻¹)*z 2*z 6 +
    (m⁻¹)*z 2*z 10) * unit2

def f12 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*p*a*z 0*z 5 + p*a*z 1*z 8 + p*a*z 2*z 3 + p*a*z 2*z 7 - p*a*z 5*z 8 + 1/2*p*(m⁻¹)*z 0*z 13 -
    1/4*p*(m⁻¹)*z 6^2 - p*(m⁻¹)*z 6*z 10 + 1/2*p*(m⁻¹)*z 8*z 13 + 1/4*p*((m + 1)⁻¹)*z 2^2 + p*z 0*z 8 +
    1/2*p*z 0*z 13 - 1/4*p*z 2^2 + 1/2*p*z 2*z 6 + p*z 2*z 10 - 1/4*p*z 6^2 - p*z 6*z 10 - p*z 8^2 + p*z
    8*z 9 + 1/2*p*z 8*z 13 + 9/4*m*z 4^2 - a*(m⁻¹)*z 3*z 6 + 2*a*z 0*z 5 + a*z 1*z 8 + a*z 2*z 3 + a*z
    2*z 7 - 6*a*z 3*z 4 + a*z 4*z 7 - a*z 5*z 8 - 1/2*(m⁻¹)*z 0*z 13 + 1/2*(m⁻¹)*z 8*z 13 + 1/4*((m +
    1)⁻¹)*z 2^2 + z 0*z 8 + 1/2*z 0*z 13 - 1/4*z 2^2 + 1/2*z 2*z 6 + z 2*z 10 - 2*z 3^2 - 4*z 3*z 11 -
    5*z 3*z 12 - 11/2*z 4*z 6 - 5*z 4*z 10 - 1/4*z 6^2 - z 6*z 10 - z 8^2 + z 8*z 9 + 1/2*z 8*z 13

theorem read_f12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 12) = f12 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient27 d, coefficient28 d, coefficient29 d, coefficient30 d, coefficient31 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b0_2 d a, read_b0_3 d a, read_b0_4 d a, read_b0_6 d a, read_b0_8 d a,
    read_b1_3 d a, read_b2_3 d a, read_b2_4 d a, read_l0_0 d a, read_l0_2 d a, read_l0_3 d a,
    read_l0_4 d a, read_l0_6 d a, read_l0_8 d a, read_l1_3 d a, read_l2_0 d a, read_l2_1 d a,
    read_l2_3 d a, read_l2_4 d a, read_l2_5 d a]
  try simp only [b0_0, b0_2, b0_3, b0_4, b0_6, b0_8, b1_3, b2_3, b2_4, l0_0, l0_2, l0_3, l0_4, l0_6, l0_8, l1_3,
    l2_0, l2_1, l2_3, l2_4, l2_5]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient27 d,
    coefficient28 d, coefficient29 d, coefficient30 d, coefficient31 d]
  unfold f12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (p*a*((m + 1)⁻¹)*z 2*z 3 + p*((m + 1)⁻¹)*z 2*z 6 + p*((m + 1)⁻¹)*z 2*z 10 + a*((m + 1)⁻¹)*z 2*z 3 - 3*a*z
    3*z 4 + ((m + 1)⁻¹)*z 2*z 6 + ((m + 1)⁻¹)*z 2*z 10 - 3*z 4*z 6 - 3*z 4*z 10) * unit0 +
    (-p*a*(m⁻¹)*z 2*z 3 - p*(m⁻¹)*z 2*z 6 - p*(m⁻¹)*z 2*z 10 - a*(m⁻¹)*z 2*z 3 - (m⁻¹)*z 2*z 6 - (m⁻¹)*z 2*z
    10) * unit2

end
end Ericksen.AppendixJ.Transverse
