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

def n0_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*z 7*z 8 - p*a*z 6*z 8 - p*a*z 8*z 10 + p*a*z 8*z 14 - 3*a^2*z 1*z 4 - 2*a^2*z 4*z 5 -
    3/2*a*(m⁻¹)*z 2*z 13 + 3/2*a*(m⁻¹)*z 4*z 13 - a*z 0*z 4 - a*z 1*z 3 + 2*a*z 1*z 11 + 3*a*z 4*z 8 -
    5*a*z 4*z 9 + 3/2*a*z 4*z 13 - 2*a*z 5*z 7 - 1/2*(m⁻¹)*z 3*z 13 + (m⁻¹)*z 7*z 13 + (m⁻¹)*z 11*z 13 +
    (p⁻¹)*z 2*z 5 - (p⁻¹)*z 4*z 5 + z 0*z 3 + 2*z 0*z 11 + 2*z 1*z 10 + 3*z 1*z 15 + z 2*z 5 + z 3*z 8 +
    3*z 3*z 9 - 1/2*z 3*z 13 - z 5*z 6 - z 5*z 10 + z 5*z 15 + z 7*z 13 + 3*z 9*z 11 + z 11*z 13

theorem read_n0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (lastField (metric s u) bx qx tx 0 0) = n0_0 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top0_7 d a, read_top0_9 d a, read_top0_17 d a, read_c0_2 d a, read_top1_2 d a, read_top1_4 d a,
    top0_7, top0_9, top0_17, c0_2, top1_2, top1_4]
  unfold n0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*p*m*a^2*((m + 1)⁻¹)*z 7*z 8 - p*m*a*((m + 1)⁻¹)*z 6*z 8 - p*m*a*((m + 1)⁻¹)*z 8*z 10 + p*m*a*((m +
    1)⁻¹)*z 8*z 14 - 2*p*a^2*((m + 1)⁻¹)*z 7*z 8 - p*a*((m + 1)⁻¹)*z 6*z 8 - p*a*((m + 1)⁻¹)*z 8*z 10 +
    p*a*((m + 1)⁻¹)*z 8*z 14 + 7*m*a^2*((m + 1)⁻¹)*z 1*z 4 + 4*m*a^2*((m + 1)⁻¹)*z 4*z 5 - 3*m*a*((m +
    1)⁻¹)*z 0*z 4 - 2*m*a*((m + 1)⁻¹)*z 1*z 3 - 20*m*a*((m + 1)⁻¹)*z 1*z 7 - 4*m*a*((m + 1)⁻¹)*z 1*z 11
    + m*a*((m + 1)⁻¹)*z 3*z 5 - m*a*((m + 1)⁻¹)*z 4*z 8 + 17*m*a*((m + 1)⁻¹)*z 4*z 9 + 3*m*a*((m +
    1)⁻¹)*z 4*z 13 + 9*m*a*((m + 1)⁻¹)*z 5*z 7 + 2*m*a*((m + 1)⁻¹)*z 5*z 11 + m*(p⁻¹)*((m + 1)⁻¹)*z 4*z
    5 - 5*m*((m + 1)⁻¹)*z 0*z 7 - 4*m*((m + 1)⁻¹)*z 0*z 11 + 9*m*((m + 1)⁻¹)*z 1*z 6 - 2*m*((m + 1)⁻¹)*z
    1*z 10 + 4*m*((m + 1)⁻¹)*z 1*z 14 + 4*m*((m + 1)⁻¹)*z 1*z 15 + 2*m*((m + 1)⁻¹)*z 3*z 8 + 2*m*((m +
    1)⁻¹)*z 3*z 9 - 1/2*m*((m + 1)⁻¹)*z 3*z 13 + 3*m*((m + 1)⁻¹)*z 5*z 6 + m*((m + 1)⁻¹)*z 5*z 10 -
    2*m*((m + 1)⁻¹)*z 5*z 14 + m*((m + 1)⁻¹)*z 5*z 15 + 6*m*((m + 1)⁻¹)*z 7*z 8 + 10*m*((m + 1)⁻¹)*z 7*z
    9 - m*((m + 1)⁻¹)*z 7*z 13 + 3*m*((m + 1)⁻¹)*z 8*z 11 + 6*m*((m + 1)⁻¹)*z 9*z 11 + 1/2*m*((m +
    1)⁻¹)*z 11*z 13 - 36*a^2*(m⁻¹)*((m + 1)⁻¹)*z 0*z 3 - 15*a^2*(m⁻¹)*((m + 1)⁻¹)*z 0*z 7 -
    16*a^2*(m⁻¹)*((m + 1)⁻¹)*z 1*z 6 - 6*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3*z 8 - 7*a^2*(m⁻¹)*((m + 1)⁻¹)*z 5*z 6
    - a^2*(m⁻¹)*((m + 1)⁻¹)*z 7*z 8 + 7*a^2*((m + 1)⁻¹)*z 1*z 4 + 4*a^2*((m + 1)⁻¹)*z 4*z 5 -
    1/2*a*(m⁻¹)^2*((m + 1)⁻¹)*z 6*z 13 + 3*a*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 3*z 5 - 2*a*(m⁻¹)*(p⁻¹)*((m +
    1)⁻¹)*z 5*z 7 - 23*a*(m⁻¹)*((m + 1)⁻¹)*z 0*z 6 - 38*a*(m⁻¹)*((m + 1)⁻¹)*z 0*z 10 + 2*a*(m⁻¹)*((m +
    1)⁻¹)*z 0*z 14 + 2*a*(m⁻¹)*((m + 1)⁻¹)*z 2*z 13 + 3*a*(m⁻¹)*((m + 1)⁻¹)*z 4*z 13 + 11*a*(m⁻¹)*((m +
    1)⁻¹)*z 6*z 8 - 9*a*(m⁻¹)*((m + 1)⁻¹)*z 6*z 9 - 1/2*a*(m⁻¹)*((m + 1)⁻¹)*z 6*z 13 + 9*a*(m⁻¹)*((m +
    1)⁻¹)*z 8*z 10 + a*(m⁻¹)*((m + 1)⁻¹)*z 8*z 14 - 3*a*((m + 1)⁻¹)*z 0*z 4 - 2*a*((m + 1)⁻¹)*z 1*z 3 -
    20*a*((m + 1)⁻¹)*z 1*z 7 - 4*a*((m + 1)⁻¹)*z 1*z 11 + a*((m + 1)⁻¹)*z 3*z 5 - a*((m + 1)⁻¹)*z 4*z 8
    + 17*a*((m + 1)⁻¹)*z 4*z 9 + 3*a*((m + 1)⁻¹)*z 4*z 13 + 9*a*((m + 1)⁻¹)*z 5*z 7 + 2*a*((m + 1)⁻¹)*z
    5*z 11 - 1/2*(m⁻¹)^2*(p⁻¹)*((m + 1)⁻¹)*z 3*z 13 + (m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 3*z 8 -
    1/2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 3*z 13 - (m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5*z 6 - 1/2*(m⁻¹)*((m + 1)⁻¹)*z 3*z
    13 - (m⁻¹)*((m + 1)⁻¹)*z 7*z 13 + 1/2*(m⁻¹)*((m + 1)⁻¹)*z 11*z 13 + (p⁻¹)*((m + 1)⁻¹)*z 4*z 5 -
    5*((m + 1)⁻¹)*z 0*z 7 - 4*((m + 1)⁻¹)*z 0*z 11 + 9*((m + 1)⁻¹)*z 1*z 6 - 2*((m + 1)⁻¹)*z 1*z 10 +
    4*((m + 1)⁻¹)*z 1*z 14 + 4*((m + 1)⁻¹)*z 1*z 15 + 2*((m + 1)⁻¹)*z 3*z 8 + 2*((m + 1)⁻¹)*z 3*z 9 -
    1/2*((m + 1)⁻¹)*z 3*z 13 + 3*((m + 1)⁻¹)*z 5*z 6 + ((m + 1)⁻¹)*z 5*z 10 - 2*((m + 1)⁻¹)*z 5*z 14 +
    ((m + 1)⁻¹)*z 5*z 15 + 6*((m + 1)⁻¹)*z 7*z 8 + 10*((m + 1)⁻¹)*z 7*z 9 - ((m + 1)⁻¹)*z 7*z 13 + 3*((m
    + 1)⁻¹)*z 8*z 11 + 6*((m + 1)⁻¹)*z 9*z 11 + 1/2*((m + 1)⁻¹)*z 11*z 13) * unit0 +
    (-2*p*a^2*z 7*z 8 - p*a*z 6*z 8 - p*a*z 8*z 10 + p*a*z 8*z 14 - 36*a^2*(m⁻¹)*z 0*z 3 - 15*a^2*(m⁻¹)*z 0*z
    7 - 16*a^2*(m⁻¹)*z 1*z 6 - 6*a^2*(m⁻¹)*z 3*z 8 - 7*a^2*(m⁻¹)*z 5*z 6 - a^2*(m⁻¹)*z 7*z 8 + 7*a^2*z
    1*z 4 + 4*a^2*z 4*z 5 - 1/2*a*(m⁻¹)^2*z 6*z 13 + 3*a*(m⁻¹)*(p⁻¹)*z 3*z 5 - 2*a*(m⁻¹)*(p⁻¹)*z 5*z 7 -
    23*a*(m⁻¹)*z 0*z 6 - 38*a*(m⁻¹)*z 0*z 10 + 2*a*(m⁻¹)*z 0*z 14 + 2*a*(m⁻¹)*z 2*z 13 + 3*a*(m⁻¹)*z 4*z
    13 + 11*a*(m⁻¹)*z 6*z 8 - 9*a*(m⁻¹)*z 6*z 9 - 1/2*a*(m⁻¹)*z 6*z 13 + 9*a*(m⁻¹)*z 8*z 10 + a*(m⁻¹)*z
    8*z 14 - 3*a*z 0*z 4 - 2*a*z 1*z 3 - 20*a*z 1*z 7 - 4*a*z 1*z 11 + a*z 3*z 5 - a*z 4*z 8 + 17*a*z
    4*z 9 + 3*a*z 4*z 13 + 9*a*z 5*z 7 + 2*a*z 5*z 11 - 1/2*(m⁻¹)^2*(p⁻¹)*z 3*z 13 + (m⁻¹)*(p⁻¹)*z 3*z 8
    - 1/2*(m⁻¹)*(p⁻¹)*z 3*z 13 - (m⁻¹)*(p⁻¹)*z 5*z 6 - 1/2*(m⁻¹)*z 3*z 13 - (m⁻¹)*z 7*z 13 + 1/2*(m⁻¹)*z
    11*z 13 + (p⁻¹)*z 4*z 5 - 5*z 0*z 7 - 4*z 0*z 11 + 9*z 1*z 6 - 2*z 1*z 10 + 4*z 1*z 14 + 4*z 1*z 15
    + 2*z 3*z 8 + 2*z 3*z 9 - 1/2*z 3*z 13 + 3*z 5*z 6 + z 5*z 10 - 2*z 5*z 14 + z 5*z 15 + 6*z 7*z 8 +
    10*z 7*z 9 - z 7*z 13 + 3*z 8*z 11 + 6*z 9*z 11 + 1/2*z 11*z 13) * unit2

def n1_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -4*p*a^2*(m⁻¹)*z 6*z 8 - 6*p*a^2*z 6*z 8 - 2*m*a*(p⁻¹)*z 4*z 5 + 6*m*a*z 1*z 4 - 2*m*a*z 4*z 5 -
    2*m*(p⁻¹)*z 5*z 7 - 2*m*(p⁻¹)*z 5*z 11 + 4*m*z 0*z 4 + 6*m*z 1*z 7 + 4*m*z 1*z 11 - 2*m*z 4*z 8 +
    2*m*z 4*z 9 + m*z 4*z 13 - 6*m*z 5*z 7 - 4*m*z 5*z 11 - 4*a^2*(m⁻¹)*z 6*z 8 - 8*a^2*z 1*z 3 -
    3*a^2*z 1*z 7 - 10*a^2*z 3*z 5 - a^2*z 4*z 8 - 3*a^2*z 5*z 7 - 4*a^2*z 6*z 8 - 6*a*(m⁻¹)*z 3*z 13 -
    3/2*a*(m⁻¹)*z 7*z 13 - a*(p⁻¹)*z 4*z 5 - 6*a*z 0*z 3 - a*z 0*z 7 - 18*a*z 0*z 11 - 12*a*z 0*z 12 -
    9*a*z 1*z 6 - 8*a*z 1*z 10 + 6*a*z 1*z 14 + 14*a*z 3*z 8 - 10*a*z 3*z 9 - 6*a*z 3*z 13 - 2*a*z 4*z 5
    - 4*a*z 5*z 6 - 8*a*z 5*z 10 - 6*a*z 5*z 14 + 5*a*z 7*z 8 - 5*a*z 7*z 9 - 3/2*a*z 7*z 13 + 5*a*z 8*z
    11 - 8*a*z 8*z 12 - 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 + 1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 - 2*(m⁻¹)*z 0*z 16 - (m⁻¹)*z
    2*z 13 - 2*(m⁻¹)*z 6*z 13 - (m⁻¹)*z 8*z 16 - (m⁻¹)*z 13*z 14 - 2*(p⁻¹)*z 1*z 12 + 2*(p⁻¹)*z 2*z 8 -
    (p⁻¹)*z 2*z 13 - (p⁻¹)*z 3*z 5 + 1/2*(p⁻¹)*z 4*z 13 - 3*(p⁻¹)*z 5*z 7 - 3*(p⁻¹)*z 5*z 11 + 3*(p⁻¹)*z
    5*z 12 - 9*z 0*z 6 - 8*z 0*z 10 + 6*z 0*z 14 - 7*z 0*z 15 - 2*z 0*z 16 + 2*z 2*z 8 - 2*z 2*z 13 + z
    4*z 13 - 2*z 5*z 7 - 2*z 5*z 11 + 4*z 6*z 8 - 9*z 6*z 9 - 2*z 6*z 13 + 6*z 8*z 10 + 4*z 8*z 14 + 2*z
    8*z 15 - z 8*z 16 - 11*z 9*z 10 + z 9*z 14 - z 13*z 14

theorem read_n1_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (lastField (metric s u) bx qx tx 1 0) = n1_0 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top0_4 d a, read_top1_9 d a, read_top1_17 d a, read_c0_1 d a, read_c0_5 d a, read_top0_26 d a,
    top0_4, top1_9, top1_17, c0_1, c0_5, top0_26]
  unfold n1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (-4*p*a^2*(m⁻¹)*z 6*z 8 - 5*p*a^2*z 6*z 8 - 4*a^2*(m⁻¹)*z 6*z 8 + 9*a^2*z 0*z 4 - 17*a^2*z 1*z 3 -
    4*a^2*z 1*z 7 - 14*a^2*z 3*z 5 - 3*a^2*z 4*z 8 - 4*a^2*z 5*z 7 - 4*a^2*z 6*z 8 - 8*a*(m⁻¹)*z 3*z 13
    - 3/2*a*(m⁻¹)*z 7*z 13 + a*(p⁻¹)*z 4*z 5 - 22*a*z 0*z 3 - 6*a*z 0*z 7 - 18*a*z 0*z 11 - 12*a*z 0*z
    12 - 11*a*z 1*z 6 - 16*a*z 1*z 10 + 4*a*z 1*z 14 + 11*a*z 3*z 8 - 12*a*z 3*z 9 - 8*a*z 3*z 13 -
    6*a*z 5*z 6 - 11*a*z 5*z 10 - 4*a*z 5*z 14 + a*z 7*z 8 - 2*a*z 7*z 9 - 3/2*a*z 7*z 13 + 5*a*z 8*z 11
    - 5*a*z 8*z 12 - 2*(m⁻¹)*z 0*z 16 + 1/2*(m⁻¹)*z 6*z 13 + 1/2*(m⁻¹)*z 8*z 16 - 1/2*(m⁻¹)*z 10*z 13 +
    2*(p⁻¹)*z 3*z 5 + (p⁻¹)*z 5*z 11 + (p⁻¹)*z 5*z 12 - 11*z 0*z 6 - 16*z 0*z 10 + 4*z 0*z 14 - 4*z 0*z
    15 - 2*z 0*z 16 + z 4*z 13 + 5*z 6*z 8 - 11*z 6*z 9 + 1/2*z 6*z 13 + 6*z 8*z 10 - z 8*z 14 + z 8*z
    15 + 1/2*z 8*z 16 - 8*z 9*z 10 - 1/2*z 10*z 13) * unit0

end
end Ericksen.AppendixJ.Transverse
