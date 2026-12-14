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

def cF5 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*(m⁻¹)*t^2*b + 2*a*t^2*b

theorem get_cF5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 5) = cF5 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d, coefficient8 d, coefficient9 d, coefficient10 d, coefficient11 d, coefficient12 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_1 d a, read_b0_2 d a, read_b0_3 d a, read_b0_5 d a, read_b0_6 d a, read_b0_8 d
    a, read_b1_0 d a, read_b1_2 d a, read_b1_4 d a, read_b1_5 d a, read_b1_6 d a, read_b1_8 d a]
  try simp only [b0_1, b0_2, b0_3, b0_5, b0_6, b0_8, b1_0, b1_2, b1_4, b1_5, b1_6, b1_8]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d, coefficient8 d,
    coefficient9 d, coefficient10 d, coefficient11 d, coefficient12 d, family]
  unfold cF5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (1/4*a*((m + 1)⁻¹)*x^2*b) * unit1 +
    (-p*x*t*b - x*t*b) * unit2

def cF16 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/4*((m + 1)⁻¹)*x^2*b - 2*t^2*b

theorem get_cF16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 16) = cF16 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d, coefficient35 d, coefficient36 d, coefficient37 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_6 d a, read_b0_7 d
    a, read_b1_7 d a, read_b2_3 d a, read_b2_4 d a, read_b2_7 d a]
  try simp only [b0_1, b0_2, b0_4, b0_5, b0_6, b0_7, b1_7, b2_3, b2_4, b2_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d,
    coefficient35 d, coefficient36 d, coefficient37 d, family]
  unfold cF16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (a*(p⁻¹)*((m + 1)⁻¹)*x*t*b + a*((m + 1)⁻¹)*x*t*b) * unit0 +
    (-1/4*((m + 1)⁻¹)*x^2*b + 1/4*x^2*b) * unit1 +
    (-a*(m⁻¹)*(p⁻¹)*x*t*b - a*(m⁻¹)*x*t*b) * unit2

def cF12 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*p*a*x*t*b - 1/4*p*((m + 1)⁻¹)*x^2*b + 1/4*p*x^2*b - 2*a*x*t*b - 1/4*((m + 1)⁻¹)*x^2*b + 1/4*x^2*b + 2*t^2*b

theorem get_cF12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 12) = cF12 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient27 d, coefficient28 d, coefficient29 d, coefficient30 d, coefficient31 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_2 d a, read_b0_3 d a, read_b0_4 d a, read_b0_6 d a, read_b0_8 d
    a, read_b1_3 d a, read_b2_3 d a, read_b2_4 d a]
  try simp only [b0_0, b0_2, b0_3, b0_4, b0_6, b0_8, b1_3, b2_3, b2_4]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient27 d, coefficient28 d,
    coefficient29 d, coefficient30 d, coefficient31 d, family]
  unfold cF12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-p*a*((m + 1)⁻¹)*x*t*b - a*((m + 1)⁻¹)*x*t*b) * unit0 +
    (p*a*(m⁻¹)*x*t*b + a*(m⁻¹)*x*t*b) * unit2

def cF11 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/2*p*a*x^2*b + 8*a*(m⁻¹)*t^2*b + 1/2*a*x^2*b + 8*a*t^2*b

theorem get_cF11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 11) = cF11 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient6 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_2 d a, read_b0_3 d a, read_b0_7 d a, read_b1_2 d a, read_b2_2 d a, read_b2_3 d
    a]
  try simp only [b0_2, b0_3, b0_7, b1_2, b2_2, b2_3]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient6 d, family]
  unfold cF11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (1/2*p*a*((m + 1)⁻¹)*x^2*b + 1/2*a*((m + 1)⁻¹)*x^2*b) * unit0 +
    (-1/2*p*a*(m⁻¹)*x^2*b - 1/2*a*(m⁻¹)*x^2*b) * unit2

end
end Ericksen.AppendixJ.Third
