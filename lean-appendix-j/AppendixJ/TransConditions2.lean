import AppendixJ.TransTransport1
import AppendixJ.TransTransport2
import AppendixJ.TransTransport3
import AppendixJ.TransTransport4
import AppendixJ.TransTransport5
import AppendixJ.TransTransport6
import AppendixJ.TransTransport7
import AppendixJ.TransTransport8
import AppendixJ.TransTransport9
import AppendixJ.TransProducts
import AppendixJ.TransForms

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem read_q44 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (condition s u 37) = q44 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_c1_3 d a, read_top0_16 d a, read_top0_12 d a, read_top2_14 d a, c1_3, top0_16, top0_12, top2_14]
  unfold q44
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring


theorem read_q0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (firstList (metric s u) 0) = q0 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  change quad a z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = _
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,finProdFinEquiv,labelSymbol,restore]
  have factor (b e f : ℂ) :
      b - (0 - (-2 / (labelRatio (metric s u)+1)) *
        (-(labelRatio (metric s u)+1) / (2*labelRatio (metric s u)) * e + -1/2*f)) =
      b - (m+1)⁻¹*m*e - m*f := by
    rw [add,neg]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,neg_neg]
    linear_combination (-m*(m+1)⁻¹*e) * mul_inv_cancel₀ d.hm
  simp only [map_zero,map_add,map_sub,map_smul,smul_eq_mul]
  rw [factor,read_f6 d a,read_f2 d a,read_f4 d a]
  unfold f6 f2 f4
  unfold q0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*a*((m + 1)⁻¹)*z 0*z 3 + 4*a*((m + 1)⁻¹)*z 0*z 7 + 4*a*((m + 1)⁻¹)*z 1*z 6 + 4*a*((m + 1)⁻¹)*z 3*z 8 +
    2*a*((m + 1)⁻¹)*z 5*z 6 + 2*a*((m + 1)⁻¹)*z 7*z 8 - 8*a*z 0*z 3 - 4*a*z 0*z 7 - 4*a*z 1*z 6 - 4*a*z
    3*z 8 - 2*a*z 5*z 6 - 2*a*z 7*z 8 - 2*(p⁻¹)*((m + 1)⁻¹)*z 3*z 5 + 2*(p⁻¹)*z 3*z 5 + 4*((m + 1)⁻¹)*z
    0*z 6 + 8*((m + 1)⁻¹)*z 0*z 10 - ((m + 1)⁻¹)*z 4*z 13 - 2*((m + 1)⁻¹)*z 6*z 8 + 2*((m + 1)⁻¹)*z 6*z
    9 - 2*((m + 1)⁻¹)*z 8*z 10 - 4*z 0*z 6 - 8*z 0*z 10 + z 2*z 13 + 2*z 6*z 8 - 2*z 6*z 9 + 2*z 8*z 10) * unit0 +
    (2*p*m*a*z 7*z 8 + 4*m*z 1*z 3 + 8*m*z 1*z 7 + 8*m*z 1*z 11 - 2*m*z 3*z 5 - 2*m*z 4*z 9 - m*z 4*z 13 -
    4*m*z 5*z 7 + 2*m*z 5*z 11 + 8*a*z 0*z 3 + 4*a*z 0*z 7 + 4*a*z 1*z 6 + 4*a*z 3*z 8 + 2*a*z 5*z 6 +
    2*a*z 7*z 8 - 2*(p⁻¹)*z 3*z 5 + 4*z 0*z 6 + 8*z 0*z 10 - z 4*z 13 - 2*z 6*z 8 + 2*z 6*z 9 - 2*z 8*z
    10) * unit2

end
end Ericksen.AppendixJ.Transverse
