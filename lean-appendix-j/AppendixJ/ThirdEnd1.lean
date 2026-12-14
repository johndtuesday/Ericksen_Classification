import AppendixJ.ThirdTop1
import AppendixJ.ThirdTop2
import AppendixJ.ThirdTop3
import AppendixJ.ThirdTop4
import AppendixJ.ThirdTop5
import AppendixJ.ThirdTop6
import AppendixJ.ThirdTransport1
import AppendixJ.ThirdTransport2

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def cN0_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -11/2*a*((m + 1)⁻¹)*x^2*t + 2*a*((p + 1)⁻¹)*t^3 - 2*a*t^3 - 6*a*t*b^2 - 1/4*(p⁻¹)*((m +
    1)⁻¹)*x^3 - 1/4*((m + 1)⁻¹)*x^3 + 6*x*t^2

theorem get_cN0_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 0 0) = cN0_0 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_7 d, get_cTop0_9 d, get_cTop0_17 d, get_cTr0_2 d, get_cTop1_2 d, get_cTop1_4 d, cTop0_7,
    cTop0_9, cTop0_17, cTr0_2, cTop1_2, cTop1_4]
  unfold cN0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/4*p*m*a*((m + 1)⁻¹)*x^2*t - 34*m*a*((m + 1)⁻¹)*t*b^2 + 4*m*((m + 1)⁻¹)*x*t^2 -
    32*a^3*(m⁻¹)*((m + 1)⁻¹)*t*b^2 + 2*a*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 + 7/4*a*((m + 1)⁻¹)*x^2*t - 34*a*((m + 1)⁻¹)*t*b^2 + (m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*x*t^2 + 4*((m + 1)⁻¹)*x*t^2) * unit0 +
    (-1/4*p*a*x^2*t - 32*a^3*(m⁻¹)*t*b^2 + 2*a*(m⁻¹)*((p + 1)⁻¹)*t^3 - 34*a*t*b^2 +
    (m⁻¹)*(p⁻¹)*x*t^2 + 4*x*t^2) * unit2

def cN0_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -4*p*a*((m + 1)⁻¹)*x^2*t + 4*p*a*x^2*t - p*((m + 1)⁻¹)^2*x^3 + 2*p*((m + 1)⁻¹)*x^3 - p*x^3
    - 4*a*((m + 1)⁻¹)*x^2*t + 4*a*x^2*t - (p⁻¹)*((m + 1)⁻¹)^2*x^3 + (p⁻¹)*((m + 1)⁻¹)*x^3 -
    2*((m + 1)⁻¹)^2*x^3 + 3*((m + 1)⁻¹)*x^3 - x^3

theorem get_cN0_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 0 1) = cN0_1 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_3 d, get_cTop0_7 d, get_cTop1_14 d, get_cTop0_17 d, get_cTr0_3 d, cTop0_3, cTop0_7,
    cTop1_14, cTop0_17, cTr0_3]
  unfold cN0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*p*a*x^2*t + p*((m + 1)⁻¹)*x^3 - p*x^3 + 4*a*x^2*t + (p⁻¹)*((m + 1)⁻¹)*x^3 + 2*((m +
    1)⁻¹)*x^3 - x^3) * unit2

def cN1_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  4*m*t*b^2 + 14*a^2*t*b^2 + 1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/2*a*((m + 1)⁻¹)*x^3 - 13*a*x*t^2 - 3/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 2*(p⁻¹)*x^2*t - 5*((m + 1)⁻¹)*x^2*t - 6*((p +
    1)⁻¹)*t^3 + 7*x^2*t

theorem get_cN1_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 1 0) = cN1_0 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_4 d, get_cTop1_9 d, get_cTop1_17 d, get_cTr0_1 d, get_cTr0_5 d, get_cTop0_26 d, cTop0_4,
    cTop1_9, cTop1_17, cTr0_1, cTr0_5, cTop0_26]
  unfold cN1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-10*a^2*t*b^2 - 4*a*x*t^2 - 1/4*(p⁻¹)*x^2*t) * unit0 +
    (1/4*(p⁻¹)*x^2*t + 33/4*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
