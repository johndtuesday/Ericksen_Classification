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

def cF26 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  7/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 7/4*((m + 1)⁻¹)*x^2*t - 7/4*x^2*t

theorem get_cF26 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 26) = cF26 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient22 d, coefficient23 d, coefficient24 d, coefficient25 d, coefficient26 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_8 d a, read_b1_8 d a, read_b2_2 d a, read_b2_4 d a]
  try simp only [b0_8, b1_8, b2_2, b2_4]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient22 d, coefficient23 d,
    coefficient24 d, coefficient25 d, coefficient26 d, family]
  unfold cF26
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cF9 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*a*t*b^2

theorem get_cF9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 9) = cF9 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b1_0 d a, read_b2_3 d a]
  try simp only [b0_0, b1_0, b2_3]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d, family]
  unfold cF9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cF2 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/2*p*m*x^2*t - 2*m*((p + 1)⁻¹)*t^3 + 2*m*t^3 - 6*m*t*b^2 - 6*a^2*(m⁻¹)*t*b^2 - 6*a^2*t*b^2 - 1/2*(m⁻¹)*(p⁻¹)*x^2*t + 2*(m⁻¹)*((p + 1)⁻¹)*t^3 + 12*x^2*t + 2*t^3 - 6*t*b^2

theorem get_cF2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 2) = cF2 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient6 d, coefficient18 d, coefficient19 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_1 d a, read_b0_2 d a, read_b0_4 d a, read_b0_5 d a, read_b0_7 d
    a, read_b0_8 d a, read_b1_0 d a, read_b1_2 d a, read_b1_3 d a, read_b1_5 d a, read_b1_6 d a,
    read_b1_8 d a, read_b2_2 d a]
  try simp only [b0_0, b0_1, b0_2, b0_4, b0_5, b0_7, b0_8, b1_0, b1_2, b1_3, b1_5, b1_6, b1_8, b2_2]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient6 d, coefficient18 d,
    coefficient19 d, family]
  unfold cF2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*a^2*t*b^2 + 1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 2*((m + 1)⁻¹)*x^2*t - 4*t*b^2) * unit0 +
    (1/2*p*x^2*t - 1/2*(m⁻¹)*(p⁻¹)*x^2*t - 2*(m⁻¹)*x^2*t + 2*x^2*t) * unit2

def cF4 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  6*a^2*(m⁻¹)*t*b^2 + 1/2*(m⁻¹)*(p⁻¹)*x^2*t - 2*(m⁻¹)*((p + 1)⁻¹)*t^3 - 1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 2*((m + 1)⁻¹)*x^2*t + 4*t*b^2

theorem get_cF4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 4) = cF4 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient7 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_4 d a, read_b0_8 d a, read_b1_0 d a, read_b1_3 d a, read_b1_4 d
    a, read_b1_6 d a, read_b1_8 d a, read_b2_4 d a]
  try simp only [b0_0, b0_4, b0_8, b1_0, b1_3, b1_4, b1_6, b1_8, b2_4]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient7 d, family]
  unfold cF4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 2*((m + 1)⁻¹)*x^2*t + 4*t*b^2) * unit0 +
    (1/2*(m⁻¹)*(p⁻¹)*x^2*t + 2*(m⁻¹)*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
