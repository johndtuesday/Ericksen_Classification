import AppendixJ.PencilFlow
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2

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

def w0_0 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*z 1 + a*z 5 + 1/2*(m⁻¹)*z 13 + z 0 - z 8 + z 9 + 1/2*z 13

theorem read_w0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 0 = w0_0 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_0 d a, l0_0]
  try simp [rate]
  unfold w0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 1

theorem read_w0_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 1 = w0_1 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_1 _d a, l0_1]
  try simp [rate]
  unfold w0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_2 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*(m⁻¹)*z 3 + 2*a*z 3 + 2*(m⁻¹)*z 6 + 2*(m⁻¹)*z 10 - z 2 + 2*z 6 + 2*z 10

theorem read_w0_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 2 = w0_2 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_2 d a, l0_2]
  try simp [rate]
  unfold w0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_3 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 4 + z 11 + z 12

theorem read_w0_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 3 = w0_3 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_3 d a, l0_3]
  try simp [rate]
  unfold w0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_4 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*(m⁻¹)*z 3 - 2*(m⁻¹)*z 6 - 2*(m⁻¹)*z 10 + z 4

theorem read_w0_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 4 = w0_4 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_4 d a, l0_4]
  try simp [rate]
  unfold w0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_5 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 8 - z 5

theorem read_w0_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 5 = w0_5 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_5 d a, l0_5]
  try simp [rate]
  unfold w0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w0_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 6

theorem read_w0_6 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 6 = w0_6 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_6 _d a, l0_6]
  try simp [rate]
  unfold w0_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_7 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 4 - z 3 - z 7 - z 11

theorem read_w0_7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 7 = w0_7 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_7 d a, l0_7]
  try simp [rate]
  unfold w0_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_8 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 5 + 1/2*(m⁻¹)*z 13 - z 8 + 1/2*z 13

theorem read_w0_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 8 = w0_8 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_8 d a, l0_8]
  try simp [rate]
  unfold w0_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
