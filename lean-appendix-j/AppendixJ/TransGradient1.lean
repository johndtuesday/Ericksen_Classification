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

def g0_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  7/4*m*a*((p + 1)⁻¹)*z 4^2 + m*((p + 1)⁻¹)*z 4*z 7 + m*((p + 1)⁻¹)*z 4*z 11 + 3/4*a*(m⁻¹)*((p + 1)⁻¹)*z
    6^2 - 3/4*a*(m⁻¹)*z 6^2 + 3/4*a*((m + 1)⁻¹)*z 2^2 - 5/2*a*((p + 1)⁻¹)*z 4*z 6 - a*((p + 1)⁻¹)*z 7^2
    + a*z 1^2 + 5/2*a*z 2*z 4 + 7/4*a*z 4^2 + 5/2*a*z 4*z 6 + a*z 7^2 + ((p + 1)⁻¹)*z 3*z 6 + ((p +
    1)⁻¹)*z 3*z 10 - ((p + 1)⁻¹)*z 3*z 14 - 2*((p + 1)⁻¹)*z 6*z 7 - ((p + 1)⁻¹)*z 6*z 11 - ((p + 1)⁻¹)*z
    7*z 10 + 2*z 0*z 1 + 3*z 1*z 9 + 3*z 2*z 7 + 4*z 2*z 11 - z 3*z 6 - z 3*z 10 + z 3*z 14 + z 4*z 7 +
    z 4*z 11 + 2*z 6*z 7 + z 6*z 11 + z 7*z 10

theorem read_g0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 9)) = g0_0 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f1 d a, f1]
  unfold g0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g0_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*(m⁻¹)*z 6*z 8 + p*a*z 6*z 8 + a*(m⁻¹)*z 6*z 8 - 2*a*z 0*z 4 + 2*a*z 1*z 3 + a*z 3*z 5 + a*z 6*z 8 +
    3/2*(m⁻¹)*z 3*z 13 + 2*z 0*z 3 + 2*z 0*z 11 + z 0*z 12 + 2*z 1*z 10 - z 1*z 14 - z 3*z 8 + z 3*z 9 +
    3/2*z 3*z 13 + 2*z 5*z 10 + z 5*z 14 - z 8*z 11 + z 8*z 12

theorem read_g0_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 10)) = g0_1 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f9 d a, f9]
  unfold g0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g0_2 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 7*z 8 + 1/2*(m⁻¹)*z 2*z 13 - 1/2*(m⁻¹)*z 4*z 13 + 2*z 1*z 3 + 2*z 1*z 11 - z 3*z 5 + z 4*z 9 -
    1/2*z 4*z 13 + z 5*z 11

theorem read_g0_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 11)) = g0_2 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f2 d a, read_f4 d a, f2, f4]
  unfold g0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (p*m*a*((m + 1)⁻¹)*z 7*z 8 + p*a*((m + 1)⁻¹)*z 7*z 8 + 2*m*((m + 1)⁻¹)*z 1*z 3 + 4*m*((m + 1)⁻¹)*z 1*z 7
    + 4*m*((m + 1)⁻¹)*z 1*z 11 - m*((m + 1)⁻¹)*z 3*z 5 - m*((m + 1)⁻¹)*z 4*z 9 - 1/2*m*((m + 1)⁻¹)*z 4*z
    13 - 2*m*((m + 1)⁻¹)*z 5*z 7 + m*((m + 1)⁻¹)*z 5*z 11 + 4*a*(m⁻¹)*((m + 1)⁻¹)*z 0*z 3 +
    2*a*(m⁻¹)*((m + 1)⁻¹)*z 0*z 7 + 2*a*(m⁻¹)*((m + 1)⁻¹)*z 1*z 6 + 2*a*(m⁻¹)*((m + 1)⁻¹)*z 3*z 8 +
    a*(m⁻¹)*((m + 1)⁻¹)*z 5*z 6 + a*(m⁻¹)*((m + 1)⁻¹)*z 7*z 8 - (m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 3*z 5 +
    2*(m⁻¹)*((m + 1)⁻¹)*z 0*z 6 + 4*(m⁻¹)*((m + 1)⁻¹)*z 0*z 10 - 1/2*(m⁻¹)*((m + 1)⁻¹)*z 4*z 13 -
    (m⁻¹)*((m + 1)⁻¹)*z 6*z 8 + (m⁻¹)*((m + 1)⁻¹)*z 6*z 9 - (m⁻¹)*((m + 1)⁻¹)*z 8*z 10 + 2*((m + 1)⁻¹)*z
    1*z 3 + 4*((m + 1)⁻¹)*z 1*z 7 + 4*((m + 1)⁻¹)*z 1*z 11 - ((m + 1)⁻¹)*z 3*z 5 - ((m + 1)⁻¹)*z 4*z 9 -
    1/2*((m + 1)⁻¹)*z 4*z 13 - 2*((m + 1)⁻¹)*z 5*z 7 + ((m + 1)⁻¹)*z 5*z 11) * unit0 +
    (p*a*z 7*z 8 + 4*a*(m⁻¹)*z 0*z 3 + 2*a*(m⁻¹)*z 0*z 7 + 2*a*(m⁻¹)*z 1*z 6 + 2*a*(m⁻¹)*z 3*z 8 + a*(m⁻¹)*z
    5*z 6 + a*(m⁻¹)*z 7*z 8 - (m⁻¹)*(p⁻¹)*z 3*z 5 + 2*(m⁻¹)*z 0*z 6 + 4*(m⁻¹)*z 0*z 10 - 1/2*(m⁻¹)*z 4*z
    13 - (m⁻¹)*z 6*z 8 + (m⁻¹)*z 6*z 9 - (m⁻¹)*z 8*z 10 + 2*z 1*z 3 + 4*z 1*z 7 + 4*z 1*z 11 - z 3*z 5 -
    z 4*z 9 - 1/2*z 4*z 13 - 2*z 5*z 7 + z 5*z 11) * unit2

def g0_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 3*z 8 + 1/2*p*(m⁻¹)*z 6*z 13 + p*z 0*z 14 - 1/2*p*z 2*z 13 + 1/2*p*z 6*z 13 + p*z 8*z 10 +
    1/2*(m⁻¹)*z 2*z 13 + 2*(m⁻¹)*z 4*z 13 - z 4*z 8 + 2*z 4*z 13 + 3*z 5*z 12

theorem read_g0_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 12)) = g0_3 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f14 d a, f14]
  unfold g0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g0_4 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 4^2 + 2*m*z 4*z 7 + 2*m*z 4*z 11 + 4*a*z 3^2 - 2*a*z 4*z 6 - 4*((m + 1)⁻¹)*z 2*z 12 + 2*z 1*z
    13 + 4*z 2*z 12 + 2*z 3*z 6 + 4*z 3*z 10 + z 5*z 13 - 2*z 6*z 11 - 2*z 6*z 12

theorem read_g0_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 13)) = g0_4 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f5 d a, f5]
  unfold g0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*a*((m + 1)⁻¹)*z 3^2 - 2*a*((m + 1)⁻¹)*z 4*z 6 + 2*((m + 1)⁻¹)*z 1*z 13 + 2*((m + 1)⁻¹)*z 3*z 6 + 4*((m
    + 1)⁻¹)*z 3*z 10 + ((m + 1)⁻¹)*z 5*z 13 - 2*((m + 1)⁻¹)*z 6*z 11 - 2*((m + 1)⁻¹)*z 6*z 12) * unit0 +
    (-2*m*a*z 4^2 + 2*m*z 4*z 7 + 2*m*z 4*z 11 + 4*a*z 3^2 - 2*a*z 4*z 6 + 2*z 1*z 13 + 4*z 2*z 12 + 2*z 3*z
    6 + 4*z 3*z 10 + z 5*z 13 - 2*z 6*z 11 - 2*z 6*z 12) * unit2

def g0_5 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*(m⁻¹)*z 6*z 8 + p*a*z 6*z 8 + a*(m⁻¹)*z 6*z 8 + a*z 3*z 5 + a*z 6*z 8 + 3/2*(m⁻¹)*z 3*z 13 - (p⁻¹)*z
    2*z 5 - (p⁻¹)*z 4*z 5 + z 0*z 12 - z 2*z 5 + 3/2*z 3*z 13 + z 5*z 10 + 2*z 5*z 14 + z 8*z 12

theorem read_g0_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (X 14)) = g0_5 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f17 d a, f17]
  unfold g0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
