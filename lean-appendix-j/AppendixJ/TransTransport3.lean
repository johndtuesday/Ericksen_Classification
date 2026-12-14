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

def top0_26 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*z 6*z 8 + a*(m⁻¹)*z 3*z 13 - 2*a*(p⁻¹)*z 4*z 5 + a*z 1*z 14 + a*z 3*z 8 + a*z 3*z 13 - 3*a*z 5*z
    6 - 3*a*z 5*z 14 + a*z 7*z 8 + a*z 8*z 11 - 3*a*z 8*z 12 - 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 - 13/2*(m⁻¹)*z
    6*z 13 - 3/2*(m⁻¹)*z 8*z 16 + (m⁻¹)*z 10*z 13 - 3/2*(m⁻¹)*z 13*z 14 + 2*(p⁻¹)*z 1*z 12 - (p⁻¹)*z 4*z
    8 + (p⁻¹)*z 5*z 7 + (p⁻¹)*z 5*z 11 + 3*(p⁻¹)*z 5*z 12 + z 0*z 14 + 1/2*z 2*z 13 - 13/2*z 6*z 13 + z
    8*z 10 - 3/2*z 8*z 16 + z 10*z 13 - 3/2*z 13*z 14

theorem read_top0_26 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 26) = top0_26 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 26]
  simp only [polar,read_f26 d a,read_lift26 d a,lift26,f26,Pi.add_apply]
  try simp only [dir_b, dir_t, read_g0_3 d a, g0_3]
  try simp only [Pi.add_apply, read_w0_1 d a, read_w0_2 d a, read_w0_4 d a, read_w0_5 d a, read_w0_6 d a, read_w0_7 d
    a, read_w0_8 d a, read_w0_11 d a, read_w0_12 d a, read_w0_13 d a, read_w0_14 d a, w0_1, w0_2,
    w0_4, w0_5, w0_6, w0_7, w0_8, w0_11, w0_12, w0_13, w0_14]
  try simp [rate]
  unfold top0_26
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (a*z 1*z 14 + a*z 3*z 8 + a*z 7*z 8 + a*z 8*z 11 + 1/2*(m⁻¹)*z 6*z 13 + z 0*z 14 - 1/2*z 2*z 13 + 1/2*z
    6*z 13 + z 8*z 10) * unit1

def top1_17 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*m*a^2*z 4*z 8 - 2*p*m*a*z 7*z 8 - 2*p*m*a*z 8*z 11 + 2*p*a^2*(m⁻¹)*z 6*z 8 + p*a^2*z 2*z 8 -
    2*p*a^2*z 4*z 8 + p*a^2*z 6*z 8 - 2*p*a*z 7*z 8 - 2*p*a*z 8*z 11 - 2*m*a^2*z 4*z 8 + 2*m*a*(p⁻¹)*z
    4*z 5 + 4*m*a*z 4*z 5 - 2*m*a*z 7*z 8 - 2*m*a*z 8*z 11 + 2*m*(p⁻¹)*z 5*z 7 + 2*m*(p⁻¹)*z 5*z 11 +
    4*m*z 5*z 7 + 4*m*z 5*z 11 + 2*a^2*(m⁻¹)*z 6*z 8 + a^2*z 2*z 8 + 3*a^2*z 3*z 5 - 2*a^2*z 4*z 8 +
    2*a^2*z 6*z 8 + a*(m⁻¹)*(p⁻¹)*z 5*z 6 + 3/2*a*(m⁻¹)*z 3*z 13 + a*(m⁻¹)*z 5*z 6 - 2*a*(m⁻¹)*z 7*z 13
    - a*(p⁻¹)*z 2*z 5 - a*(p⁻¹)*z 4*z 5 + a*(p⁻¹)*z 5*z 6 + 2*a*z 0*z 12 + a*z 1*z 14 - a*z 2*z 5 + a*z
    3*z 8 + 3/2*a*z 3*z 13 + 2*a*z 4*z 5 + a*z 5*z 6 + 3*a*z 5*z 10 - a*z 5*z 14 - a*z 7*z 8 - 2*a*z 7*z
    13 - a*z 8*z 11 - 2*a*z 8*z 12 + 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 + 1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 - 1/2*(m⁻¹)*z
    0*z 16 + 1/2*(m⁻¹)*z 2*z 13 - 3/2*(m⁻¹)*z 6*z 13 - 1/2*(m⁻¹)*z 8*z 16 - 2*(m⁻¹)*z 10*z 13 - (m⁻¹)*z
    13*z 14 - (p⁻¹)*z 2*z 8 + 1/2*(p⁻¹)*z 2*z 13 - (p⁻¹)*z 4*z 8 + 1/2*(p⁻¹)*z 4*z 13 + 2*(p⁻¹)*z 5*z 7
    + 2*(p⁻¹)*z 5*z 11 + 3*(p⁻¹)*z 5*z 12 + z 0*z 14 - 1/2*z 0*z 16 - z 2*z 8 + 1/2*z 2*z 13 + 2*z 5*z 7
    + 2*z 5*z 11 - 3/2*z 6*z 13 + z 8*z 10 + 3*z 8*z 14 - 1/2*z 8*z 16 - 2*z 10*z 13 - z 13*z 14

theorem read_top1_17 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 17) = top1_17 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 17]
  simp only [polar,read_f17 d a,read_lift17 d a,lift17,f17,Pi.add_apply]
  try simp only [dir_b, dir_t, read_g1_3 d a, g1_3]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d a, read_w1_6 d
    a, read_w1_8 d a, read_w1_10 d a, read_w1_12 d a, read_w1_13 d a, read_w1_14 d a, w1_0, w1_2,
    w1_3, w1_4, w1_5, w1_6, w1_8, w1_10, w1_12, w1_13, w1_14]
  try simp [rate]
  unfold top1_17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-2*p*a^2*z 4*z 8 - 2*p*a*z 7*z 8 - 2*p*a*z 8*z 11 - 2*a^2*z 4*z 8 - 2*a*z 7*z 8 - 2*a*z 8*z 11) * unit0 +
    (a*(m⁻¹)*z 5*z 6 + a*z 5*z 6) * unit1

end
end Ericksen.AppendixJ.Transverse
