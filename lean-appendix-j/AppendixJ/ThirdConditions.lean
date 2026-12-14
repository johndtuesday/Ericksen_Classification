import AppendixJ.ThirdForms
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

theorem get_c7 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (condition s u 0) = c7 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop0_6 d, get_cTop0_2 d, get_cTop0_4 d, cTop0_6, cTop0_2, cTop0_4]
  unfold c7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (28*a^2*((m + 1)⁻¹)*t*b^2 - 20*a^2*t*b^2 + 8*a*((m + 1)⁻¹)*x*t^2 - 8*a*x*t^2 +
    1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 1/2*(p⁻¹)*x^2*t) * unit0 +
    (2*p*m*a*x*t^2 + 4*m*((p + 1)⁻¹)*t^3 - 4*m*t^3 + 32*m*t*b^2 + 28*a^2*t*b^2 + 8*a*x*t^2 + 1/2*(p⁻¹)*x^2*t - 19*x^2*t) * unit2

theorem get_c18 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (condition s u 11) = c18 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTop1_6 d, get_cTop1_2 d, get_cTop1_4 d, cTop1_6, cTop1_2, cTop1_4]
  unfold c18
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-64*a^3*((m + 1)⁻¹)*t*b^2 + 64*a^3*t*b^2 + 4*a*((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 - 4*a*((p + 1)⁻¹)*t^3 + 2*(p⁻¹)*((m + 1)⁻¹)*x*t^2 - 2*(p⁻¹)*x*t^2) * unit0 +
    (-1/2*p*m*a*x^2*t + 1/2*p*a*x^2*t - 68*m*a*t*b^2 + 8*m*x*t^2 - 64*a^3*t*b^2 + 4*a*((p
    + 1)⁻¹)*t^3 + 1/2*a*x^2*t + 2*(p⁻¹)*x*t^2) * unit2

def c44 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -p^2*a^2*((m + 1)⁻¹)*x^2*b + p^2*a^2*x^2*b + 4*p*a^2*(m⁻¹)*t^2*b - 2*p*a^2*((m + 1)⁻¹)*x^2*b + p*a^2*x^2*b + 6*p*a^2*t^2*b - 2*p*a*x*t*b + p*((m + 1)⁻¹)*x^2*b - p*x^2*b + 4*a^2*(m⁻¹)*t^2*b - a^2*((m + 1)⁻¹)*x^2*b + 4*a^2*t^2*b - 2*a*x*t*b +
    (p⁻¹)*((m + 1)⁻¹)*x^2*b + 2*((m + 1)⁻¹)*x^2*b - x^2*b

theorem get_c44 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (condition s u 37) = c44 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_cTr1_3 d, get_cTop0_16 d, get_cTop0_12 d, get_cTop2_14 d, cTr1_3, cTop0_16, cTop0_12, cTop2_14]
  unfold c44
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

theorem get_c0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (firstList (metric s u) 0) = c0 m p a x t b := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  change cube a (family a x t b) (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = _
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,finProdFinEquiv,labelSymbol,restore]
  have factor (b e f : ℂ) :
      b - (0 - (-2 / (labelRatio (metric s u)+1)) *
        (-(labelRatio (metric s u)+1) / (2*labelRatio (metric s u)) * e + -1/2*f)) =
      b - (m+1)⁻¹*m*e - m*f := by
    rw [add,neg]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,neg_neg]
    linear_combination (-m*(m+1)⁻¹*e) * mul_inv_cancel₀ d.hm
  simp only [map_zero,map_add,map_sub,map_smul,smul_eq_mul]
  rw [factor,get_cF6 d,get_cF2 d,get_cF4 d]
  unfold cF6 cF2 cF4
  unfold c0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (6*a^2*((m + 1)⁻¹)*t*b^2 - 6*a^2*t*b^2 + 1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 1/2*(p⁻¹)*x^2*t -
    2*((m + 1)⁻¹)*((p + 1)⁻¹)*t^3 + 2*((p + 1)⁻¹)*t^3) * unit0 +
    (1/2*p*m*x^2*t - 1/2*p*x^2*t + 2*m*((p + 1)⁻¹)*t^3 - 2*m*t^3 + 6*m*t*b^2 + 6*a^2*t*b^2 + 1/2*(p⁻¹)*x^2*t - 2*((p + 1)⁻¹)*t^3 - 10*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
