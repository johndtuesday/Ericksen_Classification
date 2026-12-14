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

def top0_9 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a^2*(m⁻¹)*z 5*z 6 - 2*p*a^2*z 3*z 8 - p*a^2*z 5*z 6 - 2*p*a^2*z 7*z 8 - 1/2*p*a*(m⁻¹)^2*z 6*z 13 -
    4*p*a*(m⁻¹)*z 6*z 8 - 3/2*p*a*(m⁻¹)*z 6*z 13 - 2*p*a*z 0*z 14 + 1/2*p*a*z 2*z 13 - 4*p*a*z 6*z 8 -
    p*a*z 6*z 13 - 3*p*a*z 8*z 10 - 2*p*a*z 8*z 14 - 6*a^2*(m⁻¹)*z 0*z 3 - 2*a^2*(m⁻¹)*z 1*z 6 -
    2*a^2*(m⁻¹)*z 3*z 8 - a^2*(m⁻¹)*z 5*z 6 + 6*a^2*z 1*z 4 + 3*a^2*z 4*z 5 - a^2*z 5*z 6 -
    1/2*a*(m⁻¹)^2*z 6*z 13 - 4*a*(m⁻¹)*z 0*z 6 - 4*a*(m⁻¹)*z 0*z 10 - 3/2*a*(m⁻¹)*z 2*z 13 -
    3/2*a*(m⁻¹)*z 4*z 13 - 4*a*(m⁻¹)*z 6*z 8 - a*(m⁻¹)*z 6*z 13 + 13*a*z 0*z 4 - 22*a*z 1*z 3 - 14*a*z
    1*z 11 - 5*a*z 1*z 12 - 6*a*z 3*z 5 - a*z 4*z 8 - a*z 4*z 9 - 3/2*a*z 4*z 13 - 8*a*z 5*z 11 - 9*a*z
    5*z 12 - 4*a*z 6*z 8 - 1/2*a*z 6*z 13 - 1/2*(m⁻¹)*z 1*z 16 - 13/2*(m⁻¹)*z 3*z 13 - 3/2*(m⁻¹)*z 5*z
    16 - 2*(m⁻¹)*z 11*z 13 - 5/2*(m⁻¹)*z 12*z 13 - (p⁻¹)*z 2*z 5 - (p⁻¹)*z 4*z 5 - 15*z 0*z 3 - 14*z 0*z
    11 - 5*z 0*z 12 - 12*z 1*z 10 + 6*z 1*z 14 - 2*z 1*z 15 - 1/2*z 1*z 16 - z 2*z 5 + 7*z 3*z 8 - 8*z
    3*z 9 - 13/2*z 3*z 13 - 7*z 5*z 10 + 2*z 5*z 14 - 2*z 5*z 15 - 3/2*z 5*z 16 + 7*z 8*z 11 + z 8*z 12
    - 3*z 9*z 11 - 2*z 9*z 12 - 2*z 11*z 13 - 5/2*z 12*z 13

theorem read_top0_9 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 9) = top0_9 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, dir_b, dir_t,
    read_b0_3 d a, read_b0_4 d a, read_g0_1 d a, read_g0_2 d a, read_g0_3 d a, read_g0_5 d a, b0_3,
    b0_4, g0_1, g0_2, g0_3, g0_5]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d a, read_w0_6 d
    a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a, read_w0_12 d a, read_w0_13 d a,
    read_w0_14 d a, w0_0, w0_1, w0_3, w0_4, w0_5, w0_6, w0_8, w0_9, w0_10, w0_11, w0_12, w0_13,
    w0_14]
  try simp [rate]
  unfold top0_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def top1_9 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*m*a^2*z 4*z 8 - 2*p*m*a*z 7*z 8 - 2*p*m*a*z 8*z 11 + 2*p*a^2*(m⁻¹)*z 6*z 8 + p*a^2*z 2*z 8 -
    2*p*a^2*z 4*z 8 + p*a^2*z 6*z 8 - 2*p*a*z 7*z 8 - 2*p*a*z 8*z 11 - 2*m*a^2*z 4*z 8 + 4*m*a*z 1*z 4 +
    4*m*a*z 4*z 5 - 2*m*a*z 7*z 8 - 2*m*a*z 8*z 11 + 12*m*z 1*z 7 + 8*m*z 1*z 11 - 4*m*z 4*z 9 + 4*m*z
    5*z 11 + 2*a^2*(m⁻¹)*z 6*z 8 - 12*a^2*z 0*z 4 + 9*a^2*z 1*z 3 + a^2*z 2*z 8 + 7*a^2*z 3*z 5 + a^2*z
    5*z 7 + 2*a^2*z 6*z 8 + a*(m⁻¹)*(p⁻¹)*z 5*z 6 + 5/2*a*(m⁻¹)*z 3*z 13 + a*(m⁻¹)*z 5*z 6 - 2*a*(m⁻¹)*z
    7*z 13 + a*(p⁻¹)*z 5*z 6 + 15*a*z 0*z 3 + 3*a*z 0*z 7 + 4*a*z 0*z 11 + 2*a*z 0*z 12 - a*z 1*z 6 +
    6*a*z 1*z 10 + a*z 1*z 14 + 3*a*z 3*z 9 + 5/2*a*z 3*z 13 + 4*a*z 5*z 6 + 7*a*z 5*z 10 - a*z 5*z 14 +
    a*z 7*z 8 - 3*a*z 7*z 9 - 2*a*z 7*z 13 - 3*a*z 8*z 11 - 2*a*z 8*z 12 + 1/2*(m⁻¹)*(p⁻¹)*z 2*z 13 +
    1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 - 1/2*(m⁻¹)*z 0*z 16 + 1/2*(m⁻¹)*z 6*z 13 - 1/2*(m⁻¹)*z 8*z 16 -
    5/2*(m⁻¹)*z 10*z 13 - 1/2*(m⁻¹)*z 13*z 14 - 2*(p⁻¹)*z 1*z 12 - 2*(p⁻¹)*z 3*z 5 + 1/2*(p⁻¹)*z 4*z 13
    - (p⁻¹)*z 5*z 7 - 2*(p⁻¹)*z 5*z 11 + 2*(p⁻¹)*z 5*z 12 + 6*z 0*z 10 + z 0*z 14 - 2*z 0*z 15 - 1/2*z
    0*z 16 - 3/2*z 2*z 13 + z 6*z 9 + 1/2*z 6*z 13 + z 8*z 10 + 5*z 8*z 14 + z 8*z 15 - 1/2*z 8*z 16 -
    3*z 9*z 10 + z 9*z 14 - 5/2*z 10*z 13 - 1/2*z 13*z 14

theorem read_top1_9 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 9) = top1_9 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, dir_b, dir_t,
    read_b1_3 d a, read_b1_4 d a, read_g1_1 d a, read_g1_2 d a, read_g1_3 d a, read_g1_5 d a, b1_3,
    b1_4, g1_1, g1_2, g1_3, g1_5]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d a, read_w1_6 d
    a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a, read_w1_12 d a, read_w1_13 d a,
    read_w1_14 d a, w1_0, w1_1, w1_3, w1_4, w1_5, w1_6, w1_8, w1_9, w1_10, w1_11, w1_12, w1_13,
    w1_14]
  try simp [rate]
  unfold top1_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-2*p*a^2*z 4*z 8 - 2*p*a*z 7*z 8 - 2*p*a*z 8*z 11 - 2*a^2*z 4*z 8 - 2*a*z 7*z 8 - 2*a*z 8*z 11) * unit0 +
    (a*(m⁻¹)*z 5*z 6 + a*z 5*z 6) * unit1

end
end Ericksen.AppendixJ.Transverse
