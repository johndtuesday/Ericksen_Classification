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

def cF6 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/2*p*m*x^2*t - 1/2*p*((m + 1)⁻¹)*x^2*t + 1/2*p*x^2*t - 2*m*((p + 1)⁻¹)*t^3 + 2*m*t^3 -
    6*m*t*b^2 - 4*a^2*t*b^2 - 2*((m + 1)⁻¹)*x^2*t + 2*x^2*t

theorem get_cF6 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 6) = cF6 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient20 d, coefficient21 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_1 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_7 d
    a, read_b1_5 d a, read_b1_6 d a]
  try simp only [b0_0, b0_1, b0_4, b0_5, b0_6, b0_7, b1_5, b1_6]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient20 d, coefficient21 d,
    family]
  unfold cF6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*a^2*t*b^2) * unit0 +
    (1/2*p*x^2*t + 2*x^2*t) * unit2

def cF0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*m*t^2*b + 3*a^2*b^3 + 2*a*x*t*b - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b + 2*((m + 1)⁻¹)*x^2*b - 3*((p + 1)⁻¹)*t^2*b - 2*x^2*b + 2*t^2*b

theorem get_cF0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 0) = cF0 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient13 d, coefficient14 d, coefficient15 d, coefficient16 d, coefficient17 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_2 d a, read_b0_3 d a, read_b0_4 d a, read_b0_6 d a, read_b0_7 d
    a, read_b1_0 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a, read_b1_8 d a]
  try simp only [b0_0, b0_2, b0_3, b0_4, b0_6, b0_7, b1_0, b1_3, b1_5, b1_6, b1_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d, coefficient13 d,
    coefficient14 d, coefficient15 d, coefficient16 d, coefficient17 d, family]
  unfold cF0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (3*a*((m + 1)⁻¹)*x*t*b + 2*t^2*b) * unit0 +
    (-3*a*(m⁻¹)*x*t*b) * unit2

def cF1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  3/4*a*((m + 1)⁻¹)*x^2*b - a*((p + 1)⁻¹)*t^2*b + a*t^2*b + a*b^3 + 3*x*t*b

theorem get_cF1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 1) = cF1 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient1 d, coefficient2 d, coefficient3 d, coefficient4 d, coefficient5 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_1 d a, read_b1_2 d a, read_b1_3 d a, read_b1_4 d a, read_b1_6 d a, read_b1_7 d
    a]
  try simp only [b0_1, b1_2, b1_3, b1_4, b1_6, b1_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient1 d, coefficient2 d,
    coefficient3 d, coefficient4 d, coefficient5 d, family]
  unfold cF1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (3*x*t*b) * unit2

def cF8 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  4*m*t^2*b + 4*t^2*b

theorem get_cF8 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 8) = cF8 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient22 d, coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_8 d
    a, read_b1_0 d a, read_b1_2 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a, read_b1_7 d a,
    read_b1_8 d a]
  try simp only [b0_1, b0_2, b0_4, b0_5, b0_6, b0_8, b1_0, b1_2, b1_3, b1_5, b1_6, b1_7, b1_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d, coefficient22 d,
    coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d, family]
  unfold cF8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (a*(p⁻¹)*((m + 1)⁻¹)*x*t*b + a*((m + 1)⁻¹)*x*t*b + 2*t^2*b) * unit0 +
    (-1/4*((m + 1)⁻¹)*x^2*b + 1/4*x^2*b) * unit1 +
    (-a*(m⁻¹)*(p⁻¹)*x*t*b - a*(m⁻¹)*x*t*b) * unit2

end
end Ericksen.AppendixJ.Third
