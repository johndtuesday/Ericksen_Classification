import AppendixJ.QuadPass
import AppendixJ.ThirdForce1
import AppendixJ.ThirdForce2
import AppendixJ.ThirdForce3
import AppendixJ.ThirdForce4
import AppendixJ.ThirdForce5

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def cG1_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t^2*b + 3*a^2*b^3 + 2*a*x*t*b - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b + 2*((m + 1)⁻¹)*x^2*b - 3*((p + 1)⁻¹)*t^2*b - 2*x^2*b - 2*t^2*b

theorem get_cG1_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 0) = cG1_0 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF0 d, get_cF8 d, cF0, cF8]
  unfold cG1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG1_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t*b^2 - 3*a^2*t*b^2 - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - ((m + 1)⁻¹)*x^2*t + ((p +
    1)⁻¹)*t^3 + x^2*t

theorem get_cG1_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 1) = cG1_1 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF4 d, cF4]
  unfold cG1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-3*a^2*t*b^2 - 1/4*(p⁻¹)*x^2*t + ((p + 1)⁻¹)*t^3) * unit0 +
    (1/4*(p⁻¹)*x^2*t + x^2*t) * unit2

def cG1_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cG1_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 2) = cG1_2 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF7 d, get_cF9 d, get_cF17 d, cF7, cF9, cF17]
  unfold cG1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG1_3 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*p*((m + 1)⁻¹)*x^3 - 1/4*p*x^3 + 1/4*((m + 1)⁻¹)*x^3 - 1/4*x^3 + 4*x*t^2

theorem get_cG1_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 3) = cG1_3 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF3 d, get_cF7 d, get_cF17 d, cF3, cF7, cF17]
  unfold cG1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG1_4 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  8*m*t^2*b

theorem get_cG1_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 4) = cG1_4 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF8 d, cF8]
  unfold cG1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*m*t^2*b) * unit2

def cG1_5 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -7/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 7/4*((m + 1)⁻¹)*x^2*t + 7/4*x^2*t

theorem get_cG1_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 1 5) = cG1_5 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF26 d, cF26]
  unfold cG1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
