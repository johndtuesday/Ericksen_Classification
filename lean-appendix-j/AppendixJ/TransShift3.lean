import AppendixJ.PencilFlow
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity4
import AppendixJ.TransVelocity5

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

def w1_1 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 1 + z 9

theorem read_w1_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 1 = w1_1 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_1 _d a, l1_1]
  try simp [rate]
  unfold w1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_2 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 + a*z 2 + 2*a*z 4 + 2*z 7 + 2*z 11

theorem read_w1_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 2 = w1_2 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_2 d a, l1_2]
  try simp [rate]
  unfold w1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_3 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 3 + a*z 7 + z 6 + z 10

theorem read_w1_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 3 = w1_3 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_3 d a, l1_3]
  try simp [rate]
  unfold w1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_4 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 4

theorem read_w1_4 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 4 = w1_4 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_4 _d a, l1_4]
  try simp [rate]
  unfold w1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_5 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 5 + 1/2*(m⁻¹)*z 13 - z 8 + 1/2*z 13

theorem read_w1_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 5 = w1_5 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_5 d a, l1_5]
  try simp [rate]
  unfold w1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_6 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 - a*z 6

theorem read_w1_6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 6 = w1_6 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_6 d a, l1_6]
  try simp [rate]
  unfold w1_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -z 6 - z 10 + z 14

theorem read_w1_7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 7 = w1_7 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_7 d a, l1_7]
  try simp [rate]
  unfold w1_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_8 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 8 - (p⁻¹)*z 5

theorem read_w1_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 8 = w1_8 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_8 d a, l1_8]
  try simp [rate]
  unfold w1_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_9 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -3*a^2*z 1 - 2*a^2*z 5 - a*(m⁻¹)*z 13 - a*z 0 + 3*a*z 8 - 3*a*z 9 - a*z 13 - (p⁻¹)*z 5

theorem read_w1_9 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 9 = w1_9 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_9 d a, l1_9]
  try simp [rate]
  unfold w1_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
