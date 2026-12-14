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

def cG2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cG2_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 0) = cG2_0 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only []
  unfold cG2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def cG2_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^2*b + 1/4*p*a*x^2*b - 1/4*a*((m + 1)⁻¹)*x^2*b + 1/4*a*x^2*b +
    4*a*t^2*b

theorem get_cG2_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 1) = cG2_1 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF11 d, cF11]
  unfold cG2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*a*((m + 1)⁻¹)*t^2*b) * unit0 +
    (1/4*p*a*x^2*b + 1/4*a*x^2*b + 4*a*t^2*b) * unit2

def cG2_2 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b + 1/4*((m + 1)⁻¹)*x^2*b + 2*t^2*b

theorem get_cG2_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 2) = cG2_2 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF16 d, cF16]
  unfold cG2_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG2_3 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*p*a*x*t*b - 1/4*p*((m + 1)⁻¹)*x^2*b + 1/4*p*x^2*b - 2*a*x*t*b - 1/4*(p⁻¹)*((m +
    1)⁻¹)*x^2*b - 1/2*((m + 1)⁻¹)*x^2*b + 1/4*x^2*b

theorem get_cG2_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 3) = cG2_3 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF12 d, get_cF16 d, cF12, cF16]
  unfold cG2_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cG2_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cG2_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 4) = cG2_4 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only []
  unfold cG2_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def cG2_5 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^2*b + 1/4*p*a*x^2*b - 1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/2*a*((m +
    1)⁻¹)*x^2*b + 1/4*a*x^2*b + 2*a*t^2*b - 2*(p⁻¹)*x*t*b - 2*x*t*b

theorem get_cG2_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (second (metric s u) bx qx tx 2 5) = cG2_5 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,cube_t]
  try simp only [add]
  try simp only [neg]
  try simp only [get_cF11 d, get_cF25 d, cF11, cF25]
  unfold cG2_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*a*((m + 1)⁻¹)*t^2*b) * unit0 +
    (1/4*p*a*x^2*b + 1/4*a*x^2*b + 4*a*t^2*b) * unit2

end
end Ericksen.AppendixJ.Third
