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

theorem read_q7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (condition s u 0) = q7 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top0_6 d a, read_top0_2 d a, read_top0_4 d a, top0_6, top0_2, top0_4]
  unfold q7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*p*a^2*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 - 8*p*a^2*(m⁻¹)*z 6*z 8 + 10*p*a^2*((m + 1)⁻¹)*z 6*z 8 - 10*p*a^2*z
    6*z 8 + p*a*((m + 1)⁻¹)*z 7*z 13 + 8*a^2*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 - 8*a^2*(m⁻¹)*z 6*z 8 -
    18*a^2*((m + 1)⁻¹)*z 0*z 4 + 34*a^2*((m + 1)⁻¹)*z 1*z 3 + 8*a^2*((m + 1)⁻¹)*z 1*z 7 + 28*a^2*((m +
    1)⁻¹)*z 3*z 5 + 6*a^2*((m + 1)⁻¹)*z 4*z 8 + 8*a^2*((m + 1)⁻¹)*z 5*z 7 + 8*a^2*((m + 1)⁻¹)*z 6*z 8 +
    18*a^2*z 0*z 4 - 34*a^2*z 1*z 3 - 8*a^2*z 1*z 7 - 28*a^2*z 3*z 5 - 6*a^2*z 4*z 8 - 8*a^2*z 5*z 7 -
    8*a^2*z 6*z 8 + 20*a*(m⁻¹)*((m + 1)⁻¹)*z 3*z 13 + 3*a*(m⁻¹)*((m + 1)⁻¹)*z 7*z 13 - 16*a*(m⁻¹)*z 3*z
    13 - 3*a*(m⁻¹)*z 7*z 13 - 2*a*(p⁻¹)*((m + 1)⁻¹)*z 4*z 5 + 2*a*(p⁻¹)*z 4*z 5 + 48*a*((m + 1)⁻¹)*z 0*z
    3 + 12*a*((m + 1)⁻¹)*z 0*z 7 + 36*a*((m + 1)⁻¹)*z 0*z 11 + 24*a*((m + 1)⁻¹)*z 0*z 12 + 26*a*((m +
    1)⁻¹)*z 1*z 6 + 32*a*((m + 1)⁻¹)*z 1*z 10 - 8*a*((m + 1)⁻¹)*z 1*z 14 - 18*a*((m + 1)⁻¹)*z 3*z 8 +
    20*a*((m + 1)⁻¹)*z 3*z 9 + 20*a*((m + 1)⁻¹)*z 3*z 13 + 12*a*((m + 1)⁻¹)*z 5*z 6 + 22*a*((m + 1)⁻¹)*z
    5*z 10 + 8*a*((m + 1)⁻¹)*z 5*z 14 - 2*a*((m + 1)⁻¹)*z 7*z 8 + 4*a*((m + 1)⁻¹)*z 7*z 9 + 3*a*((m +
    1)⁻¹)*z 7*z 13 - 10*a*((m + 1)⁻¹)*z 8*z 11 + 10*a*((m + 1)⁻¹)*z 8*z 12 - 44*a*z 0*z 3 - 12*a*z 0*z 7
    - 36*a*z 0*z 11 - 24*a*z 0*z 12 - 22*a*z 1*z 6 - 32*a*z 1*z 10 + 8*a*z 1*z 14 + 22*a*z 3*z 8 -
    24*a*z 3*z 9 - 16*a*z 3*z 13 - 12*a*z 5*z 6 - 22*a*z 5*z 10 - 8*a*z 5*z 14 + 2*a*z 7*z 8 - 4*a*z 7*z
    9 - 3*a*z 7*z 13 + 10*a*z 8*z 11 - 10*a*z 8*z 12 + 4*(m⁻¹)*((m + 1)⁻¹)*z 0*z 16 + 3*(m⁻¹)*((m +
    1)⁻¹)*z 6*z 13 - (m⁻¹)*((m + 1)⁻¹)*z 8*z 16 + 5*(m⁻¹)*((m + 1)⁻¹)*z 10*z 13 - 4*(m⁻¹)*z 0*z 16 +
    (m⁻¹)*z 6*z 13 + (m⁻¹)*z 8*z 16 - (m⁻¹)*z 10*z 13 - 4*(p⁻¹)*((m + 1)⁻¹)*z 3*z 5 - 2*(p⁻¹)*((m +
    1)⁻¹)*z 5*z 11 - 2*(p⁻¹)*((m + 1)⁻¹)*z 5*z 12 + 4*(p⁻¹)*z 3*z 5 + 2*(p⁻¹)*z 5*z 11 + 2*(p⁻¹)*z 5*z
    12 + 22*((m + 1)⁻¹)*z 0*z 6 + 32*((m + 1)⁻¹)*z 0*z 10 - 8*((m + 1)⁻¹)*z 0*z 14 + 8*((m + 1)⁻¹)*z 0*z
    15 + 4*((m + 1)⁻¹)*z 0*z 16 + 4*((m + 1)⁻¹)*z 2*z 13 - 8*((m + 1)⁻¹)*z 4*z 13 - 10*((m + 1)⁻¹)*z 6*z
    8 + 18*((m + 1)⁻¹)*z 6*z 9 + 3*((m + 1)⁻¹)*z 6*z 13 - 12*((m + 1)⁻¹)*z 8*z 10 + 2*((m + 1)⁻¹)*z 8*z
    14 - 2*((m + 1)⁻¹)*z 8*z 15 - ((m + 1)⁻¹)*z 8*z 16 + 12*((m + 1)⁻¹)*z 9*z 10 + 5*((m + 1)⁻¹)*z 10*z
    13 - 22*z 0*z 6 - 32*z 0*z 10 + 8*z 0*z 14 - 8*z 0*z 15 - 4*z 0*z 16 + 2*z 4*z 13 + 10*z 6*z 8 -
    22*z 6*z 9 + z 6*z 13 + 12*z 8*z 10 - 2*z 8*z 14 + 2*z 8*z 15 + z 8*z 16 - 16*z 9*z 10 - z 10*z 13) * unit0 +
    (-2*p*m*a^2*z 4*z 8 + 2*p*m*a^2*z 5*z 7 - 4*p*m*a*z 3*z 8 + 6*p*m*a*z 7*z 8 + p*m*a*z 7*z 13 +
    8*p*a^2*(m⁻¹)*z 6*z 8 + 10*p*a^2*z 6*z 8 + p*a*z 7*z 13 - 6*m*a*z 1*z 4 - 4*m*z 0*z 4 + 30*m*z 1*z 3
    + 24*m*z 1*z 7 + 44*m*z 1*z 11 + 4*m*z 1*z 12 - 2*m*z 3*z 5 + 4*m*z 4*z 8 - 2*m*z 4*z 9 - 8*m*z 4*z
    13 + 14*m*z 5*z 11 - 2*m*z 5*z 12 + 8*a^2*(m⁻¹)*z 6*z 8 - 18*a^2*z 0*z 4 + 34*a^2*z 1*z 3 + 8*a^2*z
    1*z 7 + 28*a^2*z 3*z 5 + 6*a^2*z 4*z 8 + 8*a^2*z 5*z 7 + 8*a^2*z 6*z 8 + 20*a*(m⁻¹)*z 3*z 13 +
    3*a*(m⁻¹)*z 7*z 13 - 2*a*(p⁻¹)*z 4*z 5 + 48*a*z 0*z 3 + 12*a*z 0*z 7 + 36*a*z 0*z 11 + 24*a*z 0*z 12
    + 26*a*z 1*z 6 + 32*a*z 1*z 10 - 8*a*z 1*z 14 - 18*a*z 3*z 8 + 20*a*z 3*z 9 + 20*a*z 3*z 13 + 12*a*z
    5*z 6 + 22*a*z 5*z 10 + 8*a*z 5*z 14 - 2*a*z 7*z 8 + 4*a*z 7*z 9 + 3*a*z 7*z 13 - 10*a*z 8*z 11 +
    10*a*z 8*z 12 + 4*(m⁻¹)*z 0*z 16 + 3*(m⁻¹)*z 6*z 13 - (m⁻¹)*z 8*z 16 + 5*(m⁻¹)*z 10*z 13 - 4*(p⁻¹)*z
    3*z 5 - 2*(p⁻¹)*z 5*z 11 - 2*(p⁻¹)*z 5*z 12 + 22*z 0*z 6 + 32*z 0*z 10 - 8*z 0*z 14 + 8*z 0*z 15 +
    4*z 0*z 16 + 4*z 2*z 13 - 8*z 4*z 13 - 10*z 6*z 8 + 18*z 6*z 9 + 3*z 6*z 13 - 12*z 8*z 10 + 2*z 8*z
    14 - 2*z 8*z 15 - z 8*z 16 + 12*z 9*z 10 + 5*z 10*z 13) * unit2


theorem read_q18 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (condition s u 11) = q18 m p a z := by
  have r : -labelRatio (metric s u)-1 = m⁻¹ := by
    rw [scale_eq,d.eh]; field_simp [d.hm]
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul]
  try simp only [r]
  try simp only [scale_eq,d.eh]
  simp only [read_top1_6 d a, read_top1_2 d a, read_top1_4 d a, top1_6, top1_2, top1_4]
  unfold q18
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-72*a^2*((m + 1)⁻¹)*z 0*z 3 - 30*a^2*((m + 1)⁻¹)*z 0*z 7 - 32*a^2*((m + 1)⁻¹)*z 1*z 6 - 12*a^2*((m +
    1)⁻¹)*z 3*z 8 - 14*a^2*((m + 1)⁻¹)*z 5*z 6 - 2*a^2*((m + 1)⁻¹)*z 7*z 8 + 72*a^2*z 0*z 3 + 30*a^2*z
    0*z 7 + 32*a^2*z 1*z 6 + 12*a^2*z 3*z 8 + 14*a^2*z 5*z 6 + 2*a^2*z 7*z 8 - a*(m⁻¹)*((m + 1)⁻¹)*z 6*z
    13 + a*(m⁻¹)*z 6*z 13 + 6*a*(p⁻¹)*((m + 1)⁻¹)*z 3*z 5 - 4*a*(p⁻¹)*((m + 1)⁻¹)*z 5*z 7 - 6*a*(p⁻¹)*z
    3*z 5 + 4*a*(p⁻¹)*z 5*z 7 - 46*a*((m + 1)⁻¹)*z 0*z 6 - 76*a*((m + 1)⁻¹)*z 0*z 10 + 4*a*((m + 1)⁻¹)*z
    0*z 14 + 4*a*((m + 1)⁻¹)*z 2*z 13 + 6*a*((m + 1)⁻¹)*z 4*z 13 + 22*a*((m + 1)⁻¹)*z 6*z 8 - 18*a*((m +
    1)⁻¹)*z 6*z 9 - a*((m + 1)⁻¹)*z 6*z 13 + 18*a*((m + 1)⁻¹)*z 8*z 10 + 2*a*((m + 1)⁻¹)*z 8*z 14 +
    46*a*z 0*z 6 + 76*a*z 0*z 10 - 4*a*z 0*z 14 - 6*a*z 2*z 13 - 2*a*z 4*z 13 - 22*a*z 6*z 8 + 18*a*z
    6*z 9 + a*z 6*z 13 - 18*a*z 8*z 10 - 2*a*z 8*z 14 - (m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 3*z 13 + (m⁻¹)*(p⁻¹)*z
    3*z 13 + 2*(p⁻¹)*((m + 1)⁻¹)*z 3*z 8 - (p⁻¹)*((m + 1)⁻¹)*z 3*z 13 - 2*(p⁻¹)*((m + 1)⁻¹)*z 5*z 6 -
    2*(p⁻¹)*z 3*z 8 + (p⁻¹)*z 3*z 13 + 2*(p⁻¹)*z 5*z 6 - ((m + 1)⁻¹)*z 3*z 13 - 2*((m + 1)⁻¹)*z 7*z 13 +
    ((m + 1)⁻¹)*z 11*z 13 + 4*z 7*z 13 + 2*z 11*z 13) * unit0 +
    (-4*p*m*a^2*z 7*z 8 - 2*p*m*a*z 6*z 8 - 2*p*m*a*z 8*z 10 + 2*p*m*a*z 8*z 14 + 14*m*a^2*z 1*z 4 +
    8*m*a^2*z 4*z 5 - 6*m*a*z 0*z 4 - 4*m*a*z 1*z 3 - 40*m*a*z 1*z 7 - 8*m*a*z 1*z 11 + 2*m*a*z 3*z 5 -
    2*m*a*z 4*z 8 + 34*m*a*z 4*z 9 + 6*m*a*z 4*z 13 + 18*m*a*z 5*z 7 + 4*m*a*z 5*z 11 + 2*m*(p⁻¹)*z 4*z
    5 - 10*m*z 0*z 7 - 8*m*z 0*z 11 + 18*m*z 1*z 6 - 4*m*z 1*z 10 + 8*m*z 1*z 14 + 8*m*z 1*z 15 + 4*m*z
    3*z 8 + 4*m*z 3*z 9 - m*z 3*z 13 + 6*m*z 5*z 6 + 2*m*z 5*z 10 - 4*m*z 5*z 14 + 2*m*z 5*z 15 + 12*m*z
    7*z 8 + 20*m*z 7*z 9 - 2*m*z 7*z 13 + 6*m*z 8*z 11 + 12*m*z 9*z 11 + m*z 11*z 13 - 72*a^2*z 0*z 3 -
    30*a^2*z 0*z 7 - 32*a^2*z 1*z 6 - 12*a^2*z 3*z 8 - 14*a^2*z 5*z 6 - 2*a^2*z 7*z 8 - a*(m⁻¹)*z 6*z 13
    + 6*a*(p⁻¹)*z 3*z 5 - 4*a*(p⁻¹)*z 5*z 7 - 46*a*z 0*z 6 - 76*a*z 0*z 10 + 4*a*z 0*z 14 + 4*a*z 2*z 13
    + 6*a*z 4*z 13 + 22*a*z 6*z 8 - 18*a*z 6*z 9 - a*z 6*z 13 + 18*a*z 8*z 10 + 2*a*z 8*z 14 -
    (m⁻¹)*(p⁻¹)*z 3*z 13 + 2*(p⁻¹)*z 3*z 8 - (p⁻¹)*z 3*z 13 - 2*(p⁻¹)*z 5*z 6 - z 3*z 13 - 2*z 7*z 13 +
    z 11*z 13) * unit2

end
end Ericksen.AppendixJ.Transverse
