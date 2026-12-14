import AppendixJ.PencilFlow
import AppendixJ.TransEnd1
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity5
import AppendixJ.TransVelocity6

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

def w1_10 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 4 - 2*m*z 7 - 2*m*z 11 - 2*a^2*z 3 - a^2*z 7 - a*z 6 - 2*a*z 10

theorem read_w1_10 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 10 = w1_10 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_10 d a, l1_10]
  try simp [rate]
  unfold w1_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_11 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 7 + 2*a*z 11 + z 6 + z 15

theorem read_w1_11 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 11 = w1_11 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_11 d a, l1_11]
  try simp [rate]
  unfold w1_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_12 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*z 12 + 1/2*(m⁻¹)*z 16 - z 14 + 1/2*z 16

theorem read_w1_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 12 = w1_12 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_12 d a, l1_12]
  try simp [rate]
  unfold w1_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_z : V) : ℂ :=
  0

theorem read_w1_13 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 13 = w1_13 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_13 _d a, l1_13]
  try simp [rate]
  unfold w1_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_14 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*z 14 - (p⁻¹)*z 12

theorem read_w1_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 14 = w1_14 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_14 d a, l1_14]
  try simp [rate]
  unfold w1_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_15 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 + 2*a^2*z 3 + 2*a^2*z 7 - 9*a^2*z 11 - 6*a^2*z 12 - 2*a*(m⁻¹)*z 16 +
    3*a*z 10 + 5*a*z 14 - 4*a*z 15 - 2*a*z 16 - (p⁻¹)*z 12

theorem read_w1_15 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 15 = w1_15 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e1_0 d a, e1_0]
  try simp [rate]
  unfold w1_15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_16 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 16

theorem read_w1_16 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 16 = w1_16 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e1_1 d a, e1_1]
  try simp [rate]
  unfold w1_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 10

theorem read_w2_0 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 0 = w2_0 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_0 _d a, l2_0]
  try simp [rate]
  unfold w2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 11

theorem read_w2_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 1 = w2_1 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_1 _d a, l2_1]
  try simp [rate]
  unfold w2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Transverse
