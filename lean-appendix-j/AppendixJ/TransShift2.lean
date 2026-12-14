import AppendixJ.PencilFlow
import AppendixJ.TransEnd1
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2
import AppendixJ.TransVelocity3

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

def w0_9 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 1 + z 0 + z 9

theorem read_w0_9 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 9 = w0_9 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_9 _d a, l0_9]
  try simp [rate]
  unfold w0_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_10 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a^2*z 4 + a*z 3 + 2*a*z 11 + a*z 12 + 1/2*(m⁻¹)*z 16 - z 14 + z 15 + 1/2*z 16

theorem read_w0_10 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 10 = w0_10 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_10 d a, l0_10]
  try simp [rate]
  unfold w0_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_11 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 4 + z 3

theorem read_w0_11 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 11 = w0_11 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_11 d a, l0_11]
  try simp [rate]
  unfold w0_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_12 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 14 - 2*z 12

theorem read_w0_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 12 = w0_12 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_12 d a, l0_12]
  try simp [rate]
  unfold w0_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w0_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_z : V) : ℂ :=
  0

theorem read_w0_13 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 13 = w0_13 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_13 _d a, l0_13]
  try simp [rate]
  unfold w0_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w0_14 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 12 + 1/2*(m⁻¹)*z 16 - 2*z 14 + 1/2*z 16

theorem read_w0_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 14 = w0_14 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l0_14 d a, l0_14]
  try simp [rate]
  unfold w0_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w0_15 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a^2*z 4 - 2*a*z 3 - a*z 11 + z 10

theorem read_w0_15 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 15 = w0_15 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e0_0 d a, e0_0]
  try simp [rate]
  unfold w0_15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w0_16 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -z 16

theorem read_w0_16 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 0 z 16 = w0_16 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_e0_1 d a, e0_1]
  try simp [rate]
  unfold w0_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w1_0 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 0

theorem read_w1_0 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 1 z 0 = w1_0 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l1_0 _d a, l1_0]
  try simp [rate]
  unfold w1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
