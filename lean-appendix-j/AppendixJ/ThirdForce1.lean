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

def cF3 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/4*p*((m + 1)⁻¹)*x^3 - 1/4*p*x^3 - 2*a*t*b^2 + 1/4*((m + 1)⁻¹)*x^3 - 1/4*x^3 + 4*x*t^2

theorem get_cF3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 3) = cF3 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_1 d a, read_b0_3 d a, read_b0_5 d a, read_b0_6 d a, read_b0_7 d
    a, read_b0_8 d a, read_b1_0 d a, read_b1_3 d a, read_b1_4 d a, read_b1_5 d a, read_b2_3 d a]
  try simp only [b0_0, b0_1, b0_3, b0_5, b0_6, b0_7, b0_8, b1_0, b1_3, b1_4, b1_5, b2_3]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, family]
  unfold cF3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cF7 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t*b^2 - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^3 - 1/4*((m + 1)⁻¹)*x^3 + 4*x*t^2

theorem get_cF7 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 7) = cF7 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_0 d a, read_b0_1 d a, read_b0_6 d a, read_b0_7 d a, read_b0_8 d a, read_b1_0 d
    a, read_b1_3 d a, read_b1_4 d a, read_b1_5 d a, read_b1_7 d a, read_b1_8 d a, read_b2_7 d a]
  try simp only [b0_0, b0_1, b0_6, b0_7, b0_8, b1_0, b1_3, b1_4, b1_5, b1_7, b1_8, b2_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, family]
  unfold cF7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cF14 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -7/4*p*((m + 1)⁻¹)*x^2*t + 7/4*p*x^2*t - 7/4*((m + 1)⁻¹)*x^2*t

theorem get_cF14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 14) = cF14 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient8 d, coefficient9 d, coefficient10 d, coefficient11 d, coefficient12 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_5 d a, read_b1_5 d a, read_b2_2 d a, read_b2_4 d a]
  try simp only [b0_5, b1_5, b2_2, b2_4]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient8 d, coefficient9 d,
    coefficient10 d, coefficient11 d, coefficient12 d, family]
  unfold cF14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cF17 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -1/4*(p⁻¹)*((m + 1)⁻¹)*x^3 - 1/4*((m + 1)⁻¹)*x^3 + 4*x*t^2

theorem get_cF17 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (forceAt (metric s u) bx qx 17) = cF17 m p a x t b := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  try simp only [show metric s u 0 = s from rfl,show metric s u 1 = 1 from rfl,
    show metric s u 2 = u from rfl, coefficient0 d]
  simp [cube_mul, cube_b, quad_b, var_b, bracket, show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp
    [diff], read_b0_8 d a, read_b1_8 d a, read_b2_2 d a, read_b2_3 d a, read_b2_7 d a]
  try simp only [b0_8, b1_8, b2_2, b2_3, b2_7]
  try simp [quad_y, labelPart, labelIndex, finProdFinEquiv, smul_eq_mul, show metric s u 0 = s from rfl, show
    metric s u 1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d, family]
  unfold cF17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
