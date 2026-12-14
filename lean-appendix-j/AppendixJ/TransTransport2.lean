import AppendixJ.TransShift1
import AppendixJ.TransShift2
import AppendixJ.TransShift3
import AppendixJ.TransShift4
import AppendixJ.TransShift5
import AppendixJ.TransShift6
import AppendixJ.TransGradient1
import AppendixJ.TransGradient2
import AppendixJ.TransGradient3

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

def top1_14 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*p*m*a*z 4*z 8 + 2*p*m*z 7*z 8 + 2*p*m*z 8*z 11 + 3*p*a^2*z 3*z 8 - p*a^2*z 5*z 6 + 2*p*a*z 0*z 14 -
    1/2*p*a*z 2*z 13 + 3*p*a*z 8*z 10 - 3*p*a*z 8*z 14 + 1/2*a*(m⁻¹)*z 2*z 13 + 13/2*a*(m⁻¹)*z 4*z 13 +
    a*z 1*z 12 + a*z 3*z 5 - 3*a*z 4*z 8 + 13/2*a*z 4*z 13 + a*z 5*z 7 + a*z 5*z 11 - 3/2*(m⁻¹)*z 5*z 16
    - (m⁻¹)*z 7*z 13 - (m⁻¹)*z 11*z 13 - 3/2*(m⁻¹)*z 12*z 13 - (p⁻¹)*z 4*z 5 + z 0*z 12 + z 5*z 10 + 3*z
    5*z 14 - 3/2*z 5*z 16 - z 7*z 13 + 3*z 8*z 12 - z 11*z 13 - 3/2*z 12*z 13

theorem read_top1_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 14) = top1_14 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 14]
  simp only [polar,read_f14 d a,read_lift14 d a,lift14,f14,Pi.add_apply]
  try simp only [dir_b, dir_t, read_g1_5 d a, g1_5]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d a, read_w1_6 d
    a, read_w1_8 d a, read_w1_10 d a, read_w1_12 d a, read_w1_13 d a, read_w1_14 d a, w1_0, w1_2,
    w1_3, w1_4, w1_5, w1_6, w1_8, w1_10, w1_12, w1_13, w1_14]
  try simp [rate]
  unfold top1_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-p*a*z 4*z 13 - p*z 7*z 13 - p*z 11*z 13 - a*z 4*z 13 - z 7*z 13 - z 11*z 13) * unit0 +
    (-1/2*a*(m⁻¹)*z 2*z 13 - 1/2*a*(m⁻¹)*z 4*z 13 + a*z 1*z 12 + a*z 3*z 5 - 1/2*a*z 4*z 13 + a*z 5*z 7 + a*z
    5*z 11 + z 0*z 12 + z 5*z 10) * unit1

def top0_17 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*(m⁻¹)*z 5*z 6 - 2*p*a^2*z 3*z 8 - p*a^2*z 5*z 6 - 1/2*p*a*(m⁻¹)^2*z 6*z 13 - 3*p*a*(m⁻¹)*z 6*z 8
    - 3/2*p*a*(m⁻¹)*z 6*z 13 - 2*p*a*z 0*z 14 + p*a*z 2*z 8 + 1/2*p*a*z 2*z 13 - 3*p*a*z 6*z 8 - p*a*z
    6*z 13 - 2*p*a*z 8*z 10 - 3*p*a*z 8*z 14 - a^2*(m⁻¹)*z 5*z 6 - a^2*z 5*z 6 - 1/2*a*(m⁻¹)^2*z 6*z 13
    - 1/2*a*(m⁻¹)*z 2*z 13 + 2*a*(m⁻¹)*z 3*z 5 - 7/2*a*(m⁻¹)*z 4*z 13 - 3*a*(m⁻¹)*z 6*z 8 - a*(m⁻¹)*z
    6*z 13 + 2*a*(p⁻¹)*z 3*z 5 - 2*a*z 1*z 12 + a*z 2*z 8 - a*z 3*z 5 + 2*a*z 4*z 8 - 7/2*a*z 4*z 13 -
    3*a*z 5*z 11 - 9*a*z 5*z 12 - 3*a*z 6*z 8 - 1/2*a*z 6*z 13 - 9/2*(m⁻¹)*z 3*z 13 + 2*(m⁻¹)*z 5*z 6 +
    2*(m⁻¹)*z 5*z 10 - 3/2*(m⁻¹)*z 5*z 16 - 3/2*(m⁻¹)*z 11*z 13 - 5/2*(m⁻¹)*z 12*z 13 + (p⁻¹)*z 2*z 5 +
    3*(p⁻¹)*z 4*z 5 + 2*(p⁻¹)*z 5*z 6 + 2*(p⁻¹)*z 5*z 10 - 2*z 0*z 12 + z 2*z 5 - 9/2*z 3*z 13 + 2*z 5*z
    6 + z 5*z 14 - z 5*z 15 - 3/2*z 5*z 16 + z 8*z 12 - z 9*z 12 - 3/2*z 11*z 13 - 5/2*z 12*z 13

theorem read_top0_17 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 17) = top0_17 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 17]
  simp only [polar,read_f17 d a,read_lift17 d a,lift17,f17,Pi.add_apply]
  try simp only [dir_b, dir_t, read_g0_3 d a, g0_3]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d a, read_w0_6 d
    a, read_w0_8 d a, read_w0_10 d a, read_w0_12 d a, read_w0_13 d a, read_w0_14 d a, w0_0, w0_2,
    w0_3, w0_4, w0_5, w0_6, w0_8, w0_10, w0_12, w0_13, w0_14]
  try simp [rate]
  unfold top0_17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (a*z 2*z 8 + a*z 4*z 8) * unit1

end
end Ericksen.AppendixJ.Transverse
