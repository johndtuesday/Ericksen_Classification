import AppendixJ.PencilFlow
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7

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

def w2_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_z : V) : ℂ :=
  0

theorem read_w2_2 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 2 = w2_2 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [bracketLin,gradientLin]
  try simp [rate]
  unfold w2_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_3 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 8 + a*z 8

theorem read_w2_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 3 = w2_3 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_3 d a, l2_3]
  try simp [rate]
  unfold w2_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_4 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (m⁻¹)*z 13

theorem read_w2_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 4 = w2_4 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_4 d a, l2_4]
  try simp [rate]
  unfold w2_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 12

theorem read_w2_5 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 5 = w2_5 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_5 _d a, l2_5]
  try simp [rate]
  unfold w2_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 13

theorem read_w2_6 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 6 = w2_6 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_6 _d a, l2_6]
  try simp [rate]
  unfold w2_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_7 (_m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -(p⁻¹)*z 5 - z 5

theorem read_w2_7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 7 = w2_7 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_7 d a, l2_7]
  try simp [rate]
  unfold w2_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def w2_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 14

theorem read_w2_8 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 8 = w2_8 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_8 _d a, l2_8]
  try simp [rate]
  unfold w2_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_9 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 15

theorem read_w2_9 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 9 = w2_9 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_9 _d a, l2_9]
  try simp [rate]
  unfold w2_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def w2_10 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*z 8 - a^2*z 8 - z 13

theorem read_w2_10 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    shift s u a 2 z 10 = w2_10 m p a z := by
  simp only [shift,turn,weight_value,Function.comp_apply]
  simp only [read_l2_10 d a, l2_10]
  try simp [rate]
  unfold w2_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
