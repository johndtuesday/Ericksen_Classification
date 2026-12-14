import AppendixJ.QuadPass
import AppendixJ.TransForce1
import AppendixJ.TransForce2
import AppendixJ.TransForce3
import AppendixJ.TransForce4
import AppendixJ.TransForce5
import AppendixJ.TransForce6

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

def g2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_z : V) : ℂ :=
  0

theorem read_g2_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 9)) = g2_0 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only []
  unfold g2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def g2_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -1/4*p*a*(m⁻¹)*z 6^2 + 1/4*p*a*((m + 1)⁻¹)*z 2^2 - 2*p*a*z 0*z 8 - 1/4*p*a*z 2^2 + 1/2*p*a*z 2*z 6 -
    1/4*p*a*z 6^2 - p*a*z 8^2 - 7/4*m*a*z 4^2 - m*z 4*z 7 - m*z 4*z 11 + 1/4*a*((m + 1)⁻¹)*z 2^2 - 2*a*z
    0*z 8 - 1/4*a*z 2^2 + 1/2*a*z 2*z 6 - 2*a*z 3^2 - 2*a*z 3*z 7 + 1/2*a*z 4*z 6 - 1/4*a*z 6^2 - a*z
    8^2 + 2*((m + 1)⁻¹)*z 2*z 12 - z 1*z 13 - 2*z 2*z 12 - 3*z 3*z 6 - 4*z 3*z 10 - z 3*z 14 - 2*z 6*z 7
    - z 6*z 11 - 2*z 7*z 10

theorem read_g2_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 10)) = g2_1 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f11 d a, f11]
  unfold g2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/4*p*a*(m⁻¹)*((m + 1)⁻¹)*z 6^2 - 2*p*a*((m + 1)⁻¹)*z 0*z 8 + 1/2*p*a*((m + 1)⁻¹)*z 2*z 6 - 1/4*p*a*((m
    + 1)⁻¹)*z 6^2 - p*a*((m + 1)⁻¹)*z 8^2 - 2*a*((m + 1)⁻¹)*z 0*z 8 + 1/2*a*((m + 1)⁻¹)*z 2*z 6 -
    2*a*((m + 1)⁻¹)*z 3^2 - 2*a*((m + 1)⁻¹)*z 3*z 7 + 1/2*a*((m + 1)⁻¹)*z 4*z 6 - 1/4*a*((m + 1)⁻¹)*z
    6^2 - a*((m + 1)⁻¹)*z 8^2 - ((m + 1)⁻¹)*z 1*z 13 - 3*((m + 1)⁻¹)*z 3*z 6 - 4*((m + 1)⁻¹)*z 3*z 10 -
    ((m + 1)⁻¹)*z 3*z 14 - 2*((m + 1)⁻¹)*z 6*z 7 - ((m + 1)⁻¹)*z 6*z 11 - 2*((m + 1)⁻¹)*z 7*z 10) * unit0 +
    (-1/4*p*a*(m⁻¹)*z 6^2 - 2*p*a*z 0*z 8 - 1/4*p*a*z 2^2 + 1/2*p*a*z 2*z 6 - 1/4*p*a*z 6^2 - p*a*z 8^2 -
    7/4*m*a*z 4^2 - m*z 4*z 7 - m*z 4*z 11 - 2*a*z 0*z 8 - 1/4*a*z 2^2 + 1/2*a*z 2*z 6 - 2*a*z 3^2 -
    2*a*z 3*z 7 + 1/2*a*z 4*z 6 - 1/4*a*z 6^2 - a*z 8^2 - z 1*z 13 - 2*z 2*z 12 - 3*z 3*z 6 - 4*z 3*z 10
    - z 3*z 14 - 2*z 6*z 7 - z 6*z 11 - 2*z 7*z 10) * unit2

def g2_2 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -1/4*m*(p⁻¹)*z 4^2 - 3*a*(m⁻¹)*z 3*z 6 - 2*a*z 3*z 4 - a*z 4*z 7 - (m⁻¹)*z 0*z 13 - 15/4*(m⁻¹)*z 6^2 -
    (m⁻¹)*z 6*z 10 + (m⁻¹)*z 8*z 13 - 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 + 2*(p⁻¹)*z 1*z 5 - 1/2*(p⁻¹)*z 2*z 4
    - 1/4*(p⁻¹)*z 4^2 - (p⁻¹)*z 5^2 - 1/4*((m + 1)⁻¹)*z 2^2 + 2*z 1*z 5 - 1/2*z 2*z 4 - 2*z 3*z 7 - 2*z
    3*z 11 - 1/4*z 4^2 + 1/2*z 4*z 6 - 3*z 4*z 10 + 2*z 4*z 14 - z 5^2 - 2*z 7*z 11 + z 7*z 12

theorem read_g2_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 11)) = g2_2 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f16 d a, f16]
  unfold g2_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g2_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*p*a*z 0*z 5 + p*a*z 1*z 8 + p*a*z 2*z 3 + p*a*z 2*z 7 - p*a*z 5*z 8 + 1/2*p*(m⁻¹)*z 0*z 13 -
    1/4*p*(m⁻¹)*z 6^2 - p*(m⁻¹)*z 6*z 10 + 1/2*p*(m⁻¹)*z 8*z 13 + 1/4*p*((m + 1)⁻¹)*z 2^2 + p*z 0*z 8 +
    1/2*p*z 0*z 13 - 1/4*p*z 2^2 + 1/2*p*z 2*z 6 + p*z 2*z 10 - 1/4*p*z 6^2 - p*z 6*z 10 - p*z 8^2 + p*z
    8*z 9 + 1/2*p*z 8*z 13 + 1/4*m*(p⁻¹)*z 4^2 + 9/4*m*z 4^2 + 2*a*(m⁻¹)*z 3*z 6 + 2*a*z 0*z 5 + a*z 1*z
    8 + a*z 2*z 3 + a*z 2*z 7 - 4*a*z 3*z 4 + 2*a*z 4*z 7 - a*z 5*z 8 + 1/2*(m⁻¹)*z 0*z 13 +
    15/4*(m⁻¹)*z 6^2 + (m⁻¹)*z 6*z 10 - 1/2*(m⁻¹)*z 8*z 13 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - 2*(p⁻¹)*z 1*z
    5 + 1/2*(p⁻¹)*z 2*z 4 + 1/4*(p⁻¹)*z 4^2 + (p⁻¹)*z 5^2 + 1/2*((m + 1)⁻¹)*z 2^2 + z 0*z 8 + 1/2*z 0*z
    13 - 2*z 1*z 5 - 1/4*z 2^2 + 1/2*z 2*z 4 + 1/2*z 2*z 6 + z 2*z 10 - 2*z 3^2 + 2*z 3*z 7 - 2*z 3*z 11
    - 5*z 3*z 12 + 1/4*z 4^2 - 6*z 4*z 6 - 2*z 4*z 10 - 2*z 4*z 14 + z 5^2 - 1/4*z 6^2 - z 6*z 10 + 2*z
    7*z 11 - z 7*z 12 - z 8^2 + z 8*z 9 + 1/2*z 8*z 13

theorem read_g2_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 12)) = g2_3 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f12 d a, read_f16 d a, f12, f16]
  unfold g2_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g2_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_z : V) : ℂ :=
  0

theorem read_g2_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 13)) = g2_4 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only []
  unfold g2_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def g2_5 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -1/4*p*a*(m⁻¹)*z 6^2 + 1/4*p*a*((m + 1)⁻¹)*z 2^2 - 2*p*a*z 0*z 8 - 1/4*p*a*z 2^2 + 1/2*p*a*z 2*z 6 -
    1/4*p*a*z 6^2 - p*a*z 8^2 + 1/4*m*a*(p⁻¹)*z 4^2 - 7/4*m*a*z 4^2 + m*(p⁻¹)*z 4*z 7 + m*(p⁻¹)*z 4*z 11
    - m*z 4*z 7 - m*z 4*z 11 - 9/4*a*(m⁻¹)*z 6^2 + 1/4*a*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - a*(p⁻¹)*z 1*z 5 +
    1/2*a*(p⁻¹)*z 2*z 4 + 1/4*a*(p⁻¹)*z 4^2 + 1/2*a*((m + 1)⁻¹)*z 2^2 - 2*a*z 0*z 8 - a*z 1*z 5 -
    1/4*a*z 2^2 + 1/2*a*z 2*z 4 + 1/2*a*z 2*z 6 - 2*a*z 3^2 - 2*a*z 3*z 7 + 1/4*a*z 4^2 + 6*a*z 4*z 6 -
    1/4*a*z 6^2 + 2*a*z 7^2 - a*z 8^2 - 1/2*(m⁻¹)*(p⁻¹)*z 1*z 13 - (m⁻¹)*(p⁻¹)*z 3*z 6 - 1/2*(m⁻¹)*z 1*z
    13 - (m⁻¹)*z 3*z 6 - (p⁻¹)*z 0*z 5 + 2*(p⁻¹)*z 1*z 8 - 1/2*(p⁻¹)*z 1*z 13 + (p⁻¹)*z 2*z 3 + (p⁻¹)*z
    2*z 7 + (p⁻¹)*z 2*z 11 - (p⁻¹)*z 3*z 6 + (p⁻¹)*z 4*z 7 + (p⁻¹)*z 4*z 11 + 2*(p⁻¹)*z 5*z 8 - (p⁻¹)*z
    5*z 9 + 2*((m + 1)⁻¹)*z 2*z 12 - z 0*z 5 + 2*z 1*z 8 - 1/2*z 1*z 13 + z 2*z 3 + z 2*z 7 + z 2*z 11 -
    2*z 2*z 12 - 3*z 3*z 6 - 4*z 3*z 10 - z 3*z 14 + z 4*z 7 + z 4*z 11 + 2*z 5*z 8 - z 5*z 9 + 4*z 6*z
    7 + 4*z 6*z 11 + 2*z 7*z 10 - 5*z 7*z 14

theorem read_g2_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (X 14)) = g2_5 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f11 d a, read_f25 d a, f11, f25]
  unfold g2_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/4*p*a*(m⁻¹)*((m + 1)⁻¹)*z 6^2 - 2*p*a*((m + 1)⁻¹)*z 0*z 8 + 1/2*p*a*((m + 1)⁻¹)*z 2*z 6 - 1/4*p*a*((m
    + 1)⁻¹)*z 6^2 - p*a*((m + 1)⁻¹)*z 8^2 - 2*a*((m + 1)⁻¹)*z 0*z 8 + 1/2*a*((m + 1)⁻¹)*z 2*z 6 -
    2*a*((m + 1)⁻¹)*z 3^2 - 2*a*((m + 1)⁻¹)*z 3*z 7 + 1/2*a*((m + 1)⁻¹)*z 4*z 6 - 1/4*a*((m + 1)⁻¹)*z
    6^2 - a*((m + 1)⁻¹)*z 8^2 - ((m + 1)⁻¹)*z 1*z 13 - 3*((m + 1)⁻¹)*z 3*z 6 - 4*((m + 1)⁻¹)*z 3*z 10 -
    ((m + 1)⁻¹)*z 3*z 14 - 2*((m + 1)⁻¹)*z 6*z 7 - ((m + 1)⁻¹)*z 6*z 11 - 2*((m + 1)⁻¹)*z 7*z 10) * unit0 +
    (-1/4*p*a*(m⁻¹)*z 6^2 - 2*p*a*z 0*z 8 - 1/4*p*a*z 2^2 + 1/2*p*a*z 2*z 6 - 1/4*p*a*z 6^2 - p*a*z 8^2 -
    7/4*m*a*z 4^2 - m*z 4*z 7 - m*z 4*z 11 - 2*a*z 0*z 8 - 1/4*a*z 2^2 + 1/2*a*z 2*z 6 - 2*a*z 3^2 -
    2*a*z 3*z 7 + 1/2*a*z 4*z 6 - 1/4*a*z 6^2 - a*z 8^2 - z 1*z 13 - 2*z 2*z 12 - 3*z 3*z 6 - 4*z 3*z 10
    - z 3*z 14 - 2*z 6*z 7 - z 6*z 11 - 2*z 7*z 10) * unit2

end
end Ericksen.AppendixJ.Transverse
