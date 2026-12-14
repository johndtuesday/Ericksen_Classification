import AppendixJ.PencilFlow
import AppendixJ.TransEnd2
import AppendixJ.TransEnd3
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7
import AppendixJ.TransVelocity8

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

def w2_11 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*(m⁻¹)*z 13 + (p⁻¹)*z 5 + z 5

theorem read_w2_11 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 11 = w2_11 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_11 d a, l2_11]
  try simp [rate]
  unfold w2_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_12 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*z 5 + 1/2*p*a*(m⁻¹)*z 13 + 1/2*p*a*z 13 + a^2*z 5 + 1/2*a*(m⁻¹)*z 13 + 1/2*a*z 13 - (p⁻¹)*z 5 - z
    5

theorem read_w2_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 12 = w2_12 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_12 d a, l2_12]
  try simp [rate]
  unfold w2_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 16

theorem read_w2_13 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 13 = w2_13 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_13 _d a, l2_13]
  try simp [rate]
  unfold w2_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_14 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*z 8 - a^2*z 8 - 1/2*(m⁻¹)*(p⁻¹)*z 13 - 1/2*(m⁻¹)*z 13 + (p⁻¹)*z 8 - 1/2*(p⁻¹)*z 13 + z 8 - 1/2*z
    13

theorem read_w2_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 14 = w2_14 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_14 d a, l2_14]
  try simp [rate]
  unfold w2_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_15 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  3*a^2*(m⁻¹)*z 13 - 3*a*(p⁻¹)*z 5 - 3*a*z 5 + 1/2*(m⁻¹)*(p⁻¹)*z 13 + 1/2*(m⁻¹)*z 13 - (p⁻¹)*z 8 +
    1/2*(p⁻¹)*z 13 - z 8 - 1/2*z 13

theorem read_w2_15 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 15 = w2_15 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e2_0 d a, e2_0]
  try simp [rate]
  unfold w2_15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_16 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  4*p*a^3*((m + 1)⁻¹)*z 5 - 4*p*a^3*z 5 + 4*p*a^2*((m + 1)⁻¹)*z 8 - 4*p*a^2*z 8 - 2*p*a^2*z 13 + 4*a^3*((m
    + 1)⁻¹)*z 5 - 4*a^3*z 5 + 4*a^2*((m + 1)⁻¹)*z 8 - 4*a^2*z 8 - 2*a^2*z 13 - 4*a*(p⁻¹)*((m + 1)⁻¹)*z 5
    + 4*a*(p⁻¹)*z 5 - 4*a*((m + 1)⁻¹)*z 5 + 4*a*z 5 - 4*(p⁻¹)*((m + 1)⁻¹)*z 8 + 4*(p⁻¹)*z 8 - 2*(p⁻¹)*z
    13 - 4*((m + 1)⁻¹)*z 8 + 4*z 8 - 2*z 13

theorem read_w2_16 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 16 = w2_16 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e2_1 d a, e2_1]
  try simp [rate]
  unfold w2_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Transverse
