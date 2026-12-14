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

def n0_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -4*p*m*a*z 4*z 8 - 4*p*m*z 7*z 8 - 4*p*m*z 8*z 11 - 4*p*a^2*((m + 1)⁻¹)*z 2*z 5 + 4*p*a^2*((m + 1)⁻¹)*z
    3*z 8 + 4*p*a^2*z 2*z 5 - 2*p*a^2*z 5*z 6 - p*a*(m⁻¹)*z 6*z 13 - 4*p*a*((m + 1)⁻¹)*z 4*z 8 +
    4*p*a*((m + 1)⁻¹)*z 6*z 8 + 4*p*a*((m + 1)⁻¹)*z 8*z 10 + 2*p*a*z 2*z 13 + 4*p*a*z 4*z 8 - 2*p*a*z
    6*z 8 - p*a*z 6*z 13 - 4*p*((m + 1)⁻¹)*z 7*z 8 - 4*p*((m + 1)⁻¹)*z 8*z 11 + 4*p*z 7*z 8 + 4*p*z 8*z
    11 - 4*a^2*((m + 1)⁻¹)*z 2*z 5 + 4*a^2*z 2*z 5 + 4*a^2*z 3*z 8 - 2*a^2*z 5*z 6 - a*(m⁻¹)*z 6*z 13 +
    2*a*z 2*z 13 - 10*a*z 4*z 13 + 2*a*z 6*z 8 - a*z 6*z 13 + 4*a*z 8*z 10 + 4*(p⁻¹)*((m + 1)⁻¹)*z 2*z 5
    - 4*(p⁻¹)*z 2*z 5 + 4*((m + 1)⁻¹)*z 2*z 5 + 2*z 1*z 16 - 4*z 2*z 5 + 2*z 5*z 16 + 2*z 7*z 13 + 2*z
    11*z 13 - z 12*z 13

theorem read_n0_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (lastField (metric s u) bx qx tx 0 1) = n0_1 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top0_3 d a, read_top0_7 d a, read_top1_14 d a, read_top0_17 d a, read_c0_3 d a, top0_3, top0_7,
    top1_14, top0_17, c0_3]
  unfold n0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*p*a^2*((m + 1)⁻¹)*z 3*z 8 - 2*p*a^2*((m + 1)⁻¹)*z 5*z 6 - p*a*(m⁻¹)*((m + 1)⁻¹)*z 6*z 13 + 2*p*a*((m +
    1)⁻¹)*z 2*z 13 + 2*p*a*((m + 1)⁻¹)*z 6*z 8 - p*a*((m + 1)⁻¹)*z 6*z 13 + 4*p*a*((m + 1)⁻¹)*z 8*z 10 +
    4*a^2*((m + 1)⁻¹)*z 3*z 8 - 2*a^2*((m + 1)⁻¹)*z 5*z 6 - a*(m⁻¹)*((m + 1)⁻¹)*z 6*z 13 + 2*a*((m +
    1)⁻¹)*z 2*z 13 - 10*a*((m + 1)⁻¹)*z 4*z 13 + 2*a*((m + 1)⁻¹)*z 6*z 8 - a*((m + 1)⁻¹)*z 6*z 13 +
    4*a*((m + 1)⁻¹)*z 8*z 10 + 2*((m + 1)⁻¹)*z 1*z 16 + 2*((m + 1)⁻¹)*z 5*z 16 + 2*((m + 1)⁻¹)*z 7*z 13
    + 2*((m + 1)⁻¹)*z 11*z 13 - ((m + 1)⁻¹)*z 12*z 13) * unit0 +
    (-4*p*m*a*z 4*z 8 - 4*p*m*z 7*z 8 - 4*p*m*z 8*z 11 + 4*p*a^2*z 2*z 5 - 2*p*a^2*z 5*z 6 - p*a*(m⁻¹)*z 6*z
    13 + 2*p*a*z 2*z 13 + 4*p*a*z 4*z 8 - 2*p*a*z 6*z 8 - p*a*z 6*z 13 + 4*p*z 7*z 8 + 4*p*z 8*z 11 +
    4*a^2*z 2*z 5 + 4*a^2*z 3*z 8 - 2*a^2*z 5*z 6 - a*(m⁻¹)*z 6*z 13 + 2*a*z 2*z 13 - 10*a*z 4*z 13 +
    2*a*z 6*z 8 - a*z 6*z 13 + 4*a*z 8*z 10 - 4*(p⁻¹)*z 2*z 5 + 2*z 1*z 16 - 4*z 2*z 5 + 2*z 5*z 16 +
    2*z 7*z 13 + 2*z 11*z 13 - z 12*z 13) * unit2

def n1_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -4*p*m*a^2*z 4*z 8 - 4*p*m*a*z 7*z 8 - 4*p*m*a*z 8*z 11 - 4*p*a^2*((m + 1)⁻¹)*z 2*z 8 + 4*p*a^2*z 2*z 8
    + 2*p*a^2*z 6*z 8 - 4*m*a^2*z 4*z 8 + 4*m*a*(p⁻¹)*z 4*z 5 + 8*m*a*z 4*z 5 - 4*m*a*z 7*z 8 - 4*m*a*z
    8*z 11 + 4*m*(p⁻¹)*z 5*z 7 + 4*m*(p⁻¹)*z 5*z 11 + 8*m*z 5*z 7 + 8*m*z 5*z 11 - 4*a^2*((m + 1)⁻¹)*z
    2*z 8 - 4*a^2*((m + 1)⁻¹)*z 3*z 5 + 4*a^2*z 2*z 8 + 4*a^2*z 3*z 5 + 2*a^2*z 6*z 8 + 2*a*(p⁻¹)*z 5*z
    6 + 4*a*((m + 1)⁻¹)*z 4*z 5 - 4*a*((m + 1)⁻¹)*z 5*z 6 - 4*a*((m + 1)⁻¹)*z 5*z 10 - 2*a*z 3*z 13 -
    4*a*z 4*z 5 + 6*a*z 5*z 6 + 4*a*z 5*z 10 - 4*a*z 7*z 13 + 4*(p⁻¹)*((m + 1)⁻¹)*z 2*z 8 - 4*(p⁻¹)*z
    2*z 8 + 2*(p⁻¹)*z 2*z 13 + 4*((m + 1)⁻¹)*z 2*z 8 + 4*((m + 1)⁻¹)*z 5*z 7 + 4*((m + 1)⁻¹)*z 5*z 11 -
    2*z 0*z 16 - 4*z 2*z 8 + 2*z 2*z 13 - 4*z 5*z 7 - 4*z 5*z 11 + 6*z 6*z 13 + 2*z 8*z 16 - 6*z 10*z 13
    + z 13*z 14

theorem read_n1_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (lastField (metric s u) bx qx tx 1 1) = n1_1 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top0_26 d a, read_top1_17 d a, read_c0_5 d a, top0_26, top1_17, c0_5]
  unfold n1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (2*p*a^2*((m + 1)⁻¹)*z 6*z 8 + 2*a^2*((m + 1)⁻¹)*z 6*z 8 + 2*a*(p⁻¹)*((m + 1)⁻¹)*z 5*z 6 - 2*a*((m +
    1)⁻¹)*z 3*z 13 + 2*a*((m + 1)⁻¹)*z 5*z 6 - 4*a*((m + 1)⁻¹)*z 7*z 13 + 2*(p⁻¹)*((m + 1)⁻¹)*z 2*z 13 -
    2*((m + 1)⁻¹)*z 0*z 16 + 2*((m + 1)⁻¹)*z 2*z 13 + 6*((m + 1)⁻¹)*z 6*z 13 + 2*((m + 1)⁻¹)*z 8*z 16 -
    6*((m + 1)⁻¹)*z 10*z 13 + ((m + 1)⁻¹)*z 13*z 14) * unit0 +
    (-4*p*m*a^2*z 4*z 8 - 4*p*m*a*z 7*z 8 - 4*p*m*a*z 8*z 11 + 4*p*a^2*z 2*z 8 + 2*p*a^2*z 6*z 8 - 4*m*a^2*z
    4*z 8 + 4*m*a*(p⁻¹)*z 4*z 5 + 8*m*a*z 4*z 5 - 4*m*a*z 7*z 8 - 4*m*a*z 8*z 11 + 4*m*(p⁻¹)*z 5*z 7 +
    4*m*(p⁻¹)*z 5*z 11 + 8*m*z 5*z 7 + 8*m*z 5*z 11 + 4*a^2*z 2*z 8 + 4*a^2*z 3*z 5 + 2*a^2*z 6*z 8 +
    2*a*(p⁻¹)*z 5*z 6 - 2*a*z 3*z 13 - 4*a*z 4*z 5 + 6*a*z 5*z 6 + 4*a*z 5*z 10 - 4*a*z 7*z 13 -
    4*(p⁻¹)*z 2*z 8 + 2*(p⁻¹)*z 2*z 13 - 2*z 0*z 16 - 4*z 2*z 8 + 2*z 2*z 13 - 4*z 5*z 7 - 4*z 5*z 11 +
    6*z 6*z 13 + 2*z 8*z 16 - 6*z 10*z 13 + z 13*z 14) * unit2

end
end Ericksen.AppendixJ.Transverse
