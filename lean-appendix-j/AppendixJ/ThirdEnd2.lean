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

def cN1_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  p*a*((m + 1)⁻¹)^2*x^3 - 2*p*a*((m + 1)⁻¹)*x^3 + p*a*x^3 + a*(p⁻¹)*((m + 1)⁻¹)^2*x^3 -
    a*(p⁻¹)*((m + 1)⁻¹)*x^3 + 2*a*((m + 1)⁻¹)^2*x^3 - 3*a*((m + 1)⁻¹)*x^3 + a*x^3 + 4*(p⁻¹)*((m
    + 1)⁻¹)*x^2*t - 4*(p⁻¹)*x^2*t + 4*((m + 1)⁻¹)*x^2*t - 4*x^2*t

theorem get_cN1_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 1 1) = cN1_1 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_26 d, get_cTop1_17 d, get_cTr0_5 d, cTop0_26, cTop1_17, cTr0_5]
  unfold cN1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-p*a*((m + 1)⁻¹)*x^3 + p*a*x^3 - a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*((m + 1)⁻¹)*x^3 + a*x^3 -
    4*(p⁻¹)*x^2*t - 4*x^2*t) * unit2

def cN2_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - a*((m + 1)⁻¹)*x^2*b - 10*a*t^2*b + 3*(p⁻¹)*x*t*b + 3*x*t*b

theorem get_cN2_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 2 0) = cN2_0 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop2_17 d, get_cTr1_1 d, get_cTop0_25 d, get_cTr1_5 d, get_cTop2_9 d, cTop2_17, cTr1_1,
    cTop0_25, cTr1_5, cTop2_9]
  unfold cN2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cN2_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -12*p*a^2*((m + 1)⁻¹)*x*t*b + 12*p*a^2*x*t*b - 12*a^2*((m + 1)⁻¹)*x*t*b + 12*a^2*x*t*b - 4*a*((m + 1)⁻¹)*t^2*b + 4*a*t^2*b + 12*(p⁻¹)*((m + 1)⁻¹)*x*t*b - 12*(p⁻¹)*x*t*b + 12*((m + 1)⁻¹)*x*t*b - 12*x*t*b

theorem get_cN2_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (lastField (metric s u) bx qx tx 2 1) = cN2_1 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_25 d, get_cTop0_11 d, get_cTr1_5 d, get_cTop2_17 d, cTop0_25, cTop0_11, cTr1_5, cTop2_17]
  unfold cN2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (6*p*m*a^2*((m + 1)⁻¹)^2*x*t*b + 6*m*a^2*((m + 1)⁻¹)^2*x*t*b + 4*m*a*((m + 1)⁻¹)^2*t^2*b) * unit0 +
    (6*p*m*a^2*((m + 1)⁻¹)*x*t*b + p*m*a*((m + 1)⁻¹)*x^2*b + 12*p*a^2*x*t*b + 6*m*a^2*((m +
    1)⁻¹)*x*t*b + m*a*((m + 1)⁻¹)*x^2*b + 4*m*a*((m + 1)⁻¹)*t^2*b + 12*a^2*x*t*b +
    4*a*t^2*b - 12*(p⁻¹)*x*t*b - 12*x*t*b) * unit2

end
end Ericksen.AppendixJ.Third
