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

def cG0_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -3/4*a*((m + 1)⁻¹)*x^2*b + a*((p + 1)⁻¹)*t^2*b - a*t^2*b - a*b^3 - 3*x*t*b

theorem get_cG0_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 0) = cG0_0 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF1 d, cF1]
  unfold cG0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG0_1 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t*b^2

theorem get_cG0_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 1) = cG0_1 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF9 d, cF9]
  unfold cG0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG0_2 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*((m + 1)⁻¹)*x^2*t + 1/4*p*x^2*t - 5*((m + 1)⁻¹)*x^2*t + ((p + 1)⁻¹)*t^3 - t^3 + t*b^2

theorem get_cG0_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 2) = cG0_2 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF2 d, get_cF4 d, cF2, cF4]
  unfold cG0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (1/4*p*m*((m + 1)⁻¹)*x^2*t + m*((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 - m*((m + 1)⁻¹)*t^3 + 3*m*((m +
    1)⁻¹)*t*b^2 + 3*a^2*(m⁻¹)*((m + 1)⁻¹)*t*b^2 + 1/4*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*x^2*t -
    (m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t + ((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 - 6*((m + 1)⁻¹)*x^2*t - ((m + 1)⁻¹)*t^3 + 3*((m + 1)⁻¹)*t*b^2) * unit0 +
    (1/4*p*x^2*t + 3*a^2*(m⁻¹)*t*b^2 + 1/4*(m⁻¹)*(p⁻¹)*x^2*t - (m⁻¹)*((p + 1)⁻¹)*t^3 + ((p +
    1)⁻¹)*t^3 - t^3 + 3*t*b^2) * unit2

def cG0_3 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  7/4*p*((m + 1)⁻¹)*x^2*t - 7/4*p*x^2*t + 7/4*((m + 1)⁻¹)*x^2*t

theorem get_cG0_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 3) = cG0_3 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF14 d, cF14]
  unfold cG0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG0_4 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -4*a*t^2*b

theorem get_cG0_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 4) = cG0_4 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF5 d, cF5]
  unfold cG0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*a*((m + 1)⁻¹)*t^2*b) * unit0 +
    (-4*a*t^2*b) * unit2

def cG0_5 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/4*((m + 1)⁻¹)*x^3 - 4*x*t^2

theorem get_cG0_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 0 5) = cG0_5 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF17 d, cF17]
  unfold cG0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
