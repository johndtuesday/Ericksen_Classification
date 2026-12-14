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

def top0_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*a^2*(m⁻¹)*z 3*z 8 - p*a^2*z 2*z 5 - 4*p*a^2*z 3*z 8 + p*a^2*z 5*z 6 - 2*p*a^2*z 7*z 8 -
    1/2*p*a*(m⁻¹)*z 2*z 13 - 4*p*a*(m⁻¹)*z 6*z 8 - 2*p*a*(m⁻¹)*z 8*z 10 - 2*p*a*z 0*z 14 - p*a*z 2*z 8 -
    p*a*z 6*z 8 - 5*p*a*z 8*z 10 + p*a*z 8*z 14 - 6*a^2*(m⁻¹)*z 0*z 3 - 2*a^2*(m⁻¹)*z 1*z 6 -
    4*a^2*(m⁻¹)*z 3*z 8 + 6*a^2*z 1*z 4 - a^2*z 2*z 5 - 2*a^2*z 3*z 8 + 3*a^2*z 4*z 5 - 4*a*(m⁻¹)*z 0*z
    6 - 4*a*(m⁻¹)*z 0*z 10 - 2*a*(m⁻¹)*z 2*z 13 - a*(m⁻¹)*z 4*z 13 - 4*a*(m⁻¹)*z 6*z 8 - 2*a*(m⁻¹)*z 8*z
    10 + 14*a*z 0*z 4 - 21*a*z 1*z 3 - a*z 1*z 7 - 14*a*z 1*z 11 - 6*a*z 1*z 12 - a*z 2*z 8 - 1/2*a*z
    2*z 13 - 7*a*z 3*z 5 - a*z 4*z 8 - 2*a*z 4*z 9 - a*z 4*z 13 - 2*a*z 5*z 7 - 8*a*z 5*z 11 - 6*a*z 5*z
    12 - 4*a*z 6*z 8 - 2*a*z 8*z 10 - (m⁻¹)*z 1*z 16 - 11/2*(m⁻¹)*z 3*z 13 - (m⁻¹)*z 5*z 16 +
    1/2*(m⁻¹)*z 7*z 13 - 3/2*(m⁻¹)*z 11*z 13 - 1/2*(m⁻¹)*z 12*z 13 - 15*z 0*z 3 + z 0*z 7 - 14*z 0*z 11
    - 6*z 0*z 12 + 12*z 1*z 6 - 12*z 1*z 10 + 4*z 1*z 14 - 2*z 1*z 15 - z 1*z 16 + 8*z 3*z 8 - 9*z 3*z 9
    - 11/2*z 3*z 13 + 2*z 5*z 6 - 8*z 5*z 10 - 2*z 5*z 15 - z 5*z 16 - z 7*z 8 + 3*z 7*z 9 + 1/2*z 7*z
    13 + 8*z 8*z 11 - 4*z 9*z 11 - 2*z 9*z 12 - 3/2*z 11*z 13 - 1/2*z 12*z 13

theorem read_top0_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 3) = top0_3 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 3]
  simp only [polar,read_f3 d a,read_lift3 d a,lift3,f3,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b0_3 d a,
    read_b0_4 d a, read_b0_6 d a, read_b0_7 d a, read_g0_1 d a, read_g0_2 d a, read_g0_3 d a, b0_3,
    b0_4, b0_6, b0_7, g0_1, g0_2, g0_3]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_12 d a, read_w0_13 d a, w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9,
    w0_10, w0_11, w0_12, w0_13]
  try simp [rate]
  unfold top0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def top0_7 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*p*a^2*z 7*z 8 + p*a*(m⁻¹)*z 6*z 8 + p*a*z 2*z 8 + p*a*z 6*z 8 + p*a*z 8*z 10 - p*a*z 8*z 14 +
    6*a^2*(m⁻¹)*z 0*z 3 + 2*a^2*(m⁻¹)*z 1*z 6 + 2*a^2*(m⁻¹)*z 3*z 8 - 6*a^2*z 1*z 4 - 3*a^2*z 4*z 5 +
    4*a*(m⁻¹)*z 0*z 6 + 4*a*(m⁻¹)*z 0*z 10 + a*(m⁻¹)*z 2*z 13 + 2*a*(m⁻¹)*z 3*z 5 - 2*a*(m⁻¹)*z 4*z 13 +
    a*(m⁻¹)*z 6*z 8 + 2*a*(p⁻¹)*z 3*z 5 - 14*a*z 0*z 4 + 21*a*z 1*z 3 + a*z 1*z 7 + 14*a*z 1*z 11 +
    3*a*z 1*z 12 + a*z 2*z 8 + 5*a*z 3*z 5 + 5*a*z 4*z 8 + 2*a*z 4*z 9 - 2*a*z 4*z 13 + a*z 5*z 7 +
    4*a*z 5*z 11 + a*z 6*z 8 + 1/2*(m⁻¹)*z 1*z 16 + 2*(m⁻¹)*z 3*z 13 + 2*(m⁻¹)*z 5*z 6 + 2*(m⁻¹)*z 5*z
    10 + 2*(p⁻¹)*z 2*z 5 + 4*(p⁻¹)*z 4*z 5 + 2*(p⁻¹)*z 5*z 6 + 2*(p⁻¹)*z 5*z 10 + 15*z 0*z 3 - z 0*z 7 +
    14*z 0*z 11 + 3*z 0*z 12 - 12*z 1*z 6 + 12*z 1*z 10 - 6*z 1*z 14 + 2*z 1*z 15 + 1/2*z 1*z 16 + 2*z
    2*z 5 - 8*z 3*z 8 + 9*z 3*z 9 + 2*z 3*z 13 + 7*z 5*z 10 - z 5*z 14 + z 5*z 15 - 3*z 7*z 9 - 9*z 8*z
    11 + 4*z 9*z 11 + z 9*z 12

theorem read_top0_7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 7) = top0_7 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 7]
  simp only [polar,read_f7 d a,read_lift7 d a,lift7,f7,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b0_3 d a,
    read_b0_4 d a, read_b0_6 d a, read_b0_7 d a, read_g0_1 d a, read_g0_2 d a, read_g0_5 d a, b0_3,
    b0_4, b0_6, b0_7, g0_1, g0_2, g0_5]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_14 d a, w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9, w0_10, w0_11, w0_14]
  try simp [rate]
  unfold top0_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (a*z 2*z 8 + a*z 4*z 8) * unit1

end
end Ericksen.AppendixJ.Transverse
