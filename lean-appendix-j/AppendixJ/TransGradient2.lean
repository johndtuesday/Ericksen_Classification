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

def g1_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4*z 7 + 1/4*m*(p⁻¹)*z 4^2 - 1/4*m*((p + 1)⁻¹)*z 4^2 + 2*m*z 7^2 + 2*m*z 7*z 11 - a*(m⁻¹)*((p +
    1)⁻¹)*z 3*z 6 + 2*a*((p + 1)⁻¹)*z 3*z 4 - a*((p + 1)⁻¹)*z 4*z 7 - 6*a*z 0*z 1 - 4*a*z 0*z 5 + 4*a*z
    1*z 8 - 2*a*z 2*z 3 + 2*a*z 4*z 7 - 4*a*z 5*z 8 - 5/4*(m⁻¹)*((p + 1)⁻¹)*z 6^2 - (m⁻¹)*((p + 1)⁻¹)*z
    6*z 10 - (m⁻¹)*z 0*z 13 + (m⁻¹)*z 6^2 + 2*(m⁻¹)*z 6*z 10 - (m⁻¹)*z 8*z 13 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z
    2^2 - 2*(p⁻¹)*z 1*z 5 + 1/2*(p⁻¹)*z 2*z 4 + 1/4*(p⁻¹)*z 4^2 + (p⁻¹)*z 5^2 - 2*((m + 1)⁻¹)*z 2^2 +
    ((p + 1)⁻¹)*z 3^2 + 2*((p + 1)⁻¹)*z 3*z 7 + ((p + 1)⁻¹)*z 3*z 11 + 3/2*((p + 1)⁻¹)*z 4*z 6 + ((p +
    1)⁻¹)*z 4*z 10 - ((p + 1)⁻¹)*z 7*z 11 - ((p + 1)⁻¹)*z 7*z 12 - 3*z 0^2 + 4*z 0*z 8 - 5*z 0*z 9 - z
    0*z 13 + 2*z 2^2 - 4*z 2*z 6 - 4*z 2*z 10 + 2*z 2*z 14 + z 6^2 + 2*z 6*z 10 + 2*z 7^2 + 2*z 7*z 11 +
    2*z 8^2 + z 8*z 9 - z 8*z 13

theorem read_g1_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 9)) = g1_0 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f0 d a, read_f8 d a, f0, f8]
  unfold g1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g1_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -4*m*z 1*z 7 - 2*m*z 1*z 11 + 2*m*z 4*z 9 + 2*m*z 5*z 7 - 4*a*z 0*z 3 - 2*a*z 0*z 7 - 2*a*z 1*z 6 -
    2*a*z 3*z 8 - a*z 5*z 6 - a*z 7*z 8 + (p⁻¹)*z 3*z 5 - 2*z 0*z 6 - 4*z 0*z 10 + 1/2*z 2*z 13 + z 6*z
    8 - z 6*z 9 + z 8*z 10

theorem read_g1_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 10)) = g1_1 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f4 d a, f4]
  unfold g1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (-4*a*z 0*z 3 - 2*a*z 0*z 7 - 2*a*z 1*z 6 - 2*a*z 3*z 8 - a*z 5*z 6 - a*z 7*z 8 + (p⁻¹)*z 3*z 5 - 2*z 0*z
    6 - 4*z 0*z 10 + 1/2*z 2*z 13 + z 6*z 8 - z 6*z 9 + z 8*z 10) * unit0

def g1_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 1*z 6 + z 7*z 9 + z 8*z 11

theorem read_g1_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 11)) = g1_2 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f7 d a, read_f9 d a, read_f17 d a, f7, f9, f17]
  unfold g1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g1_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*(m⁻¹)*z 6*z 8 - p*a*z 2*z 8 + 2*p*a*z 6*z 8 + a*(m⁻¹)*z 6*z 8 - a*z 2*z 8 + a*z 6*z 8 + (m⁻¹)*z 3*z
    13 + 1/2*(m⁻¹)*z 7*z 13 - z 1*z 14 + z 3*z 13 + z 5*z 14 - z 7*z 8 + 1/2*z 7*z 13 - z 8*z 11 + 2*z
    8*z 12

theorem read_g1_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 12)) = g1_3 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f3 d a, read_f7 d a, read_f17 d a, f3, f7, f17]
  unfold g1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def g1_4 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -4*m*a*z 3*z 4 - 4*m*a*z 4*z 7 - 4*m*z 3*z 7 - 4*m*z 3*z 11 - 4*m*z 7^2 - 4*m*z 7*z 11 - 2*a*z 3*z 6 -
    2*a*z 6*z 7 + 4*((m + 1)⁻¹)*z 2*z 14 - 2*z 0*z 13 - 4*z 2*z 14 - 4*z 6*z 10 + z 8*z 13

theorem read_g1_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 13)) = g1_4 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f8 d a, f8]
  unfold g1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*a*((m + 1)⁻¹)*z 3*z 6 - 2*a*((m + 1)⁻¹)*z 6*z 7 - 2*((m + 1)⁻¹)*z 0*z 13 - 4*((m + 1)⁻¹)*z 6*z 10 +
    ((m + 1)⁻¹)*z 8*z 13) * unit0 +
    (-4*m*a*z 3*z 4 - 4*m*a*z 4*z 7 - 4*m*z 3*z 7 - 4*m*z 3*z 11 - 4*m*z 7^2 - 4*m*z 7*z 11 - 2*a*z 3*z 6 -
    2*a*z 6*z 7 - 2*z 0*z 13 - 4*z 2*z 14 - 4*z 6*z 10 + z 8*z 13) * unit2

def g1_5 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 5*z 6 + 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 + 1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 + 2*(m⁻¹)*z 6*z 13 - (p⁻¹)*z 1*z 12 +
    1/2*(p⁻¹)*z 4*z 13 - (p⁻¹)*z 5*z 7 - (p⁻¹)*z 5*z 11 - 1/2*z 2*z 13 + 2*z 6*z 13 + 3*z 8*z 14

theorem read_g1_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (X 14)) = g1_5 m p a z := by
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  have add : labelRatio (metric s u) + 1 = -m⁻¹ := by
    rw [neg]; field_simp [d.hm]
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q]
  simp only [second,restore,map_add,map_smul,smul_eq_mul,
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _]
  try simp only [add]
  try simp only [neg]
  try simp only [read_f26 d a, f26]
  unfold g1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
