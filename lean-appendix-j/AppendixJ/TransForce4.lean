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

def f0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 3*z 4 + 1/4*m*(p⁻¹)*z 4^2 - 1/4*m*((p + 1)⁻¹)*z 4^2 - 2*m*z 3*z 7 - 2*m*z 3*z 11 - a*(m⁻¹)*((p
    + 1)⁻¹)*z 3*z 6 - a*(m⁻¹)*z 3*z 6 - a*(m⁻¹)*z 6*z 7 + 2*a*((p + 1)⁻¹)*z 3*z 4 - a*((p + 1)⁻¹)*z 4*z
    7 - 6*a*z 0*z 1 - 4*a*z 0*z 5 + 4*a*z 1*z 8 - 2*a*z 2*z 3 - 2*a*z 3*z 4 - a*z 3*z 6 - 4*a*z 5*z 8 -
    a*z 6*z 7 - 5/4*(m⁻¹)*((p + 1)⁻¹)*z 6^2 - (m⁻¹)*((p + 1)⁻¹)*z 6*z 10 - 2*(m⁻¹)*z 0*z 13 + (m⁻¹)*z
    6^2 - 1/2*(m⁻¹)*z 8*z 13 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - 2*(p⁻¹)*z 1*z 5 + 1/2*(p⁻¹)*z 2*z 4 +
    1/4*(p⁻¹)*z 4^2 + (p⁻¹)*z 5^2 - 2*((m + 1)⁻¹)*z 2^2 + ((p + 1)⁻¹)*z 3^2 + 2*((p + 1)⁻¹)*z 3*z 7 +
    ((p + 1)⁻¹)*z 3*z 11 + 3/2*((p + 1)⁻¹)*z 4*z 6 + ((p + 1)⁻¹)*z 4*z 10 - ((p + 1)⁻¹)*z 7*z 11 - ((p +
    1)⁻¹)*z 7*z 12 - 3*z 0^2 + 4*z 0*z 8 - 5*z 0*z 9 - 2*z 0*z 13 + 2*z 2^2 - 4*z 2*z 6 - 4*z 2*z 10 -
    2*z 3*z 7 - 2*z 3*z 11 + z 6^2 + 2*z 8^2 + z 8*z 9 - 1/2*z 8*z 13

theorem read_f0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 0) = f0 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient13 d, coefficient14 d, coefficient15 d, coefficient16 d, coefficient17 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b0_2 d a, read_b0_3 d a, read_b0_4 d a, read_b0_6 d a, read_b0_7 d a,
    read_b1_0 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a, read_b1_8 d a, read_l0_0 d a,
    read_l0_2 d a, read_l0_3 d a, read_l0_4 d a, read_l0_6 d a, read_l0_7 d a, read_l1_0 d a,
    read_l1_1 d a, read_l1_3 d a, read_l1_5 d a, read_l1_6 d a, read_l1_8 d a, read_l2_0 d a]
  try simp only [b0_0, b0_2, b0_3, b0_4, b0_6, b0_7, b1_0, b1_3, b1_5, b1_6, b1_8, l0_0, l0_2, l0_3, l0_4, l0_6,
    l0_7, l1_0, l1_1, l1_3, l1_5, l1_6, l1_8, l2_0]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d,
    coefficient13 d, coefficient14 d, coefficient15 d, coefficient16 d, coefficient17 d]
  unfold f0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-3*a*((m + 1)⁻¹)*z 2*z 3 + a*((p + 1)⁻¹)*z 3*z 4 - 2*a*z 3*z 4 - 3*((m + 1)⁻¹)*z 2*z 6 - 3*((m + 1)⁻¹)*z
    2*z 10 + ((p + 1)⁻¹)*z 4*z 6 + ((p + 1)⁻¹)*z 4*z 10 - 2*z 3*z 7 - 2*z 3*z 11) * unit0 +
    (3*a*(m⁻¹)*z 2*z 3 + 3*(m⁻¹)*z 2*z 6 + 3*(m⁻¹)*z 2*z 10) * unit2

def f1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -7/4*m*a*((p + 1)⁻¹)*z 4^2 - m*((p + 1)⁻¹)*z 4*z 7 - m*((p + 1)⁻¹)*z 4*z 11 - 3/4*a*(m⁻¹)*((p + 1)⁻¹)*z
    6^2 + 3/4*a*(m⁻¹)*z 6^2 - 3/4*a*((m + 1)⁻¹)*z 2^2 + 5/2*a*((p + 1)⁻¹)*z 4*z 6 + a*((p + 1)⁻¹)*z 7^2
    - a*z 1^2 - 5/2*a*z 2*z 4 - 7/4*a*z 4^2 - 5/2*a*z 4*z 6 - a*z 7^2 - ((p + 1)⁻¹)*z 3*z 6 - ((p +
    1)⁻¹)*z 3*z 10 + ((p + 1)⁻¹)*z 3*z 14 + 2*((p + 1)⁻¹)*z 6*z 7 + ((p + 1)⁻¹)*z 6*z 11 + ((p + 1)⁻¹)*z
    7*z 10 - 2*z 0*z 1 - 3*z 1*z 9 - 3*z 2*z 7 - 4*z 2*z 11 + z 3*z 6 + z 3*z 10 - z 3*z 14 - z 4*z 7 -
    z 4*z 11 - 2*z 6*z 7 - z 6*z 11 - z 7*z 10

theorem read_f1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 1) = f1 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient1 d, coefficient2 d, coefficient3 d, coefficient4 d, coefficient5 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_1 d a, read_b1_2 d a, read_b1_3 d a, read_b1_4 d a, read_b1_6 d a, read_b1_7 d a,
    read_l0_1 d a, read_l1_1 d a, read_l1_2 d a, read_l1_3 d a, read_l1_4 d a, read_l1_6 d a,
    read_l1_7 d a, read_l2_1 d a]
  try simp only [b0_1, b1_2, b1_3, b1_4, b1_6, b1_7, l0_1, l1_1, l1_2, l1_3, l1_4, l1_6, l1_7, l2_1]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient1 d,
    coefficient2 d, coefficient3 d, coefficient4 d, coefficient5 d]
  unfold f1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (a*((p + 1)⁻¹)*z 4*z 6 - a*z 4*z 6 + ((p + 1)⁻¹)*z 6*z 7 + ((p + 1)⁻¹)*z 6*z 11 - z 6*z 7 - z 6*z 11) * unit0 +
    (-3*a*z 2*z 4 - 3*z 2*z 7 - 3*z 2*z 11) * unit2

def f8 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 3*z 4 - 2*m*a*z 4*z 7 - 2*m*z 3*z 7 - 2*m*z 3*z 11 - 2*m*z 7^2 - 2*m*z 7*z 11 - a*(m⁻¹)*z 3*z 6
    - a*(m⁻¹)*z 6*z 7 - 2*a*z 3*z 4 - a*z 3*z 6 - 2*a*z 4*z 7 - a*z 6*z 7 - (m⁻¹)*z 0*z 13 - 2*(m⁻¹)*z
    6*z 10 + 1/2*(m⁻¹)*z 8*z 13 - z 0*z 13 - 2*z 2*z 14 - 2*z 3*z 7 - 2*z 3*z 11 - 2*z 6*z 10 - 2*z 7^2
    - 2*z 7*z 11 + 1/2*z 8*z 13

theorem read_f8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 8) = f8 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient22 d, coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_8 d a,
    read_b1_0 d a, read_b1_2 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a, read_b1_7 d a,
    read_b1_8 d a, read_l0_1 d a, read_l0_2 d a, read_l0_4 d a, read_l0_5 d a, read_l0_6 d a,
    read_l0_8 d a, read_l1_0 d a, read_l1_2 d a, read_l1_3 d a, read_l1_5 d a, read_l1_6 d a,
    read_l1_7 d a, read_l1_8 d a, read_l2_8 d a]
  try simp only [b0_1, b0_2, b0_4, b0_5, b0_6, b0_8, b1_0, b1_2, b1_3, b1_5, b1_6, b1_7, b1_8, l0_1, l0_2, l0_4,
    l0_5, l0_6, l0_8, l1_0, l1_2, l1_3, l1_5, l1_6, l1_7, l1_8, l2_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d,
    coefficient22 d, coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  unfold f8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-a*(p⁻¹)*((m + 1)⁻¹)*z 2*z 3 - a*(p⁻¹)*z 3*z 4 - a*((m + 1)⁻¹)*z 2*z 3 - 2*a*z 3*z 4 - (p⁻¹)*((m +
    1)⁻¹)*z 2*z 6 - (p⁻¹)*((m + 1)⁻¹)*z 2*z 10 - (p⁻¹)*z 4*z 6 - (p⁻¹)*z 4*z 10 - ((m + 1)⁻¹)*z 2*z 6 -
    ((m + 1)⁻¹)*z 2*z 10 - 2*z 3*z 7 - 2*z 3*z 11) * unit0 +
    (-a*z 1*z 8 - 1/4*(m⁻¹)*z 6^2 + 1/4*((m + 1)⁻¹)*z 2^2 - z 0*z 8 - 1/4*z 2^2 + 1/2*z 2*z 6 - 1/4*z 6^2) * unit1 +
    (a*(m⁻¹)*(p⁻¹)*z 2*z 3 + a*(m⁻¹)*z 2*z 3 + (m⁻¹)*(p⁻¹)*z 2*z 6 + (m⁻¹)*(p⁻¹)*z 2*z 10 + (m⁻¹)*z 2*z 6 +
    (m⁻¹)*z 2*z 10) * unit2

end
end Ericksen.AppendixJ.Transverse
