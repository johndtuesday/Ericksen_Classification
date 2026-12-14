import AppendixJ.ThirdQTop1
import AppendixJ.ThirdQTransport1

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def qN2_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/2*a*((m + 1)⁻¹)*x^2 - 6*a*t^2 - (p⁻¹)*x*t - x*t

theorem get_qN2_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (lastField (metric s u) bx qx tx 2 0) = qN2_0 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_qTop2_17 d, get_qTr1_1 d, get_qTop0_25 d, get_qTr1_5 d, get_qTop2_9 d, qTop2_17, qTr1_1,
    qTop0_25, qTr1_5, qTop2_9]
  unfold qN2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def qN2_1 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  4*p*a^2*((m + 1)⁻¹)*x*t - 4*p*a^2*x*t + 4*a^2*((m + 1)⁻¹)*x*t - 4*a^2*x*t - 4*(p⁻¹)*((m
    + 1)⁻¹)*x*t + 4*(p⁻¹)*x*t - 4*((m + 1)⁻¹)*x*t + 4*x*t

theorem get_qN2_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (lastField (metric s u) bx qx tx 2 1) = qN2_1 m p a x t b := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [get_qTop0_25 d, get_qTop0_11 d, get_qTr1_5 d, get_qTop2_17 d, qTop0_25, qTop0_11, qTr1_5, qTop2_17]
  unfold qN2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*p*m*a^2*((m + 1)⁻¹)^2*x*t - 2*m*a^2*((m + 1)⁻¹)^2*x*t + 4*m*a*((m + 1)⁻¹)^2*t^2) * unit0 +
    (-2*p*m*a^2*((m + 1)⁻¹)*x*t - 1/2*p*m*a*((m + 1)⁻¹)*x^2 - 4*p*a^2*x*t - 2*m*a^2*((m + 1)⁻¹)*x*t - 1/2*m*a*((m + 1)⁻¹)*x^2 + 4*m*a*((m + 1)⁻¹)*t^2 - 4*a^2*x*t + 4*(p⁻¹)*x*t + 4*x*t) * unit2

end
end Ericksen.AppendixJ.Third
