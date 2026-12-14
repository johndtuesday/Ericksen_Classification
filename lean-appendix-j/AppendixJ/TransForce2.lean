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

def f17 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a*(m⁻¹)*z 6*z 8 - p*a*z 6*z 8 - a*(m⁻¹)*z 6*z 8 - a*z 3*z 5 - a*z 6*z 8 - 3/2*(m⁻¹)*z 3*z 13 +
    (p⁻¹)*z 2*z 5 + (p⁻¹)*z 4*z 5 - z 0*z 12 + z 2*z 5 - 3/2*z 3*z 13 - z 5*z 10 - 2*z 5*z 14 - z 8*z 12

theorem read_f17 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 17) = f17 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_8 d a, read_b1_8 d a, read_b2_2 d a, read_b2_3 d a, read_b2_7 d a, read_l0_8 d a,
    read_l1_8 d a, read_l2_0 d a, read_l2_3 d a, read_l2_5 d a, read_l2_6 d a, read_l2_7 d a,
    read_l2_8 d a]
  try simp only [b0_8, b1_8, b2_2, b2_3, b2_7, l0_8, l1_8, l2_0, l2_3, l2_5, l2_6, l2_7, l2_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d]
  unfold f17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def f26 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 5*z 6 - 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 - 1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 - 2*(m⁻¹)*z 6*z 13 + (p⁻¹)*z 1*z 12 -
    1/2*(p⁻¹)*z 4*z 13 + (p⁻¹)*z 5*z 7 + (p⁻¹)*z 5*z 11 + 1/2*z 2*z 13 - 2*z 6*z 13 - 3*z 8*z 14

theorem read_f26 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 26) = f26 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient22 d, coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_8 d a, read_b1_8 d a, read_b2_2 d a, read_b2_4 d a, read_l0_8 d a, read_l1_8 d a,
    read_l2_1 d a, read_l2_4 d a, read_l2_5 d a, read_l2_6 d a, read_l2_8 d a]
  try simp only [b0_8, b1_8, b2_2, b2_4, l0_8, l1_8, l2_1, l2_4, l2_5, l2_6, l2_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient22 d,
    coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  unfold f26
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (-1/2*(p⁻¹)*z 4*z 13) * unit0

def f9 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a*(m⁻¹)*z 6*z 8 - p*a*z 6*z 8 - a*(m⁻¹)*z 6*z 8 + 2*a*z 0*z 4 - 2*a*z 1*z 3 - a*z 3*z 5 - a*z 6*z 8 -
    3/2*(m⁻¹)*z 3*z 13 - 2*z 0*z 3 - 2*z 0*z 11 - z 0*z 12 - 2*z 1*z 10 + z 1*z 14 + z 3*z 8 - z 3*z 9 -
    3/2*z 3*z 13 - 2*z 5*z 10 - z 5*z 14 + z 8*z 11 - z 8*z 12

theorem read_f9 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (forceAt (metric s u) bx qx 9) = f9 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d]
  simp [quad_mul, quad_b, var_mul, base_b, var_b, bracket_lin d.spec, bracket_base, bracketBase,
    cylinderPoint, cylinderPolynomials, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff],
    read_b0_0 d a, read_b1_0 d a, read_b2_3 d a, read_l0_0 d a, read_l1_0 d a, read_l2_0 d a,
    read_l2_1 d a, read_l2_3 d a, read_l2_5 d a, read_l2_6 d a, read_l2_8 d a]
  try simp only [b0_0, b1_0, b2_3, l0_0, l1_0, l2_0, l2_1, l2_3, l2_5, l2_6, l2_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, bracketLin, show metric s u 0 = s from
    rfl, show metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d]
  unfold f9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
