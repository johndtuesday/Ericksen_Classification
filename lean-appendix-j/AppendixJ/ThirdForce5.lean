import AppendixJ.ThirdBracket
import AppendixJ.ThirdFamily
import AppendixJ.TransBracket1
import AppendixJ.TransBracket2
import AppendixJ.TransBracket3

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def cF25 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/4*a*((m + 1)⁻¹)*x^2*b - 2*a*t^2*b - 2*(p⁻¹)*x*t*b -
    2*x*t*b

theorem get_cF25 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 25) = cF25 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d, coefficient35 d, coefficient36 d, coefficient37 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_7 d a, read_b1_2 d a, read_b1_4 d a, read_b1_5 d a, read_b1_6 d a, read_b1_7 d
    a, read_b2_7 d a]
  try simp only [b0_7, b1_2, b1_4, b1_5, b1_6, b1_7, b2_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d,
    coefficient35 d, coefficient36 d, coefficient37 d, family]
  unfold cF25
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-(p⁻¹)*x*t*b - x*t*b) * unit2

def cF15 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cF15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 15) = cF15 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_6 d a, read_b1_6 d a]
  try simp only [b0_6, b1_6]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, family]
  unfold cF15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def cF20 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  8*m*t^2*b + 1/2*(p⁻¹)*x^2*b + 1/2*x^2*b + 8*t^2*b

theorem get_cF20 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 20) = cF20 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient18 d, coefficient19 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_2 d a, read_b1_2 d a, read_b1_3 d a, read_b1_7 d a, read_b2_2 d a, read_b2_4 d
    a, read_b2_7 d a]
  try simp only [b0_2, b1_2, b1_3, b1_7, b2_2, b2_4, b2_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient18 d, coefficient19 d,
    family]
  unfold cF20
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (1/2*(p⁻¹)*x^2*b + 1/2*x^2*b) * unit2

end
end Ericksen.AppendixJ.Third
