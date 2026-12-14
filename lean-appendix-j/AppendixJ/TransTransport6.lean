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

def top1_2 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  4*p*m*a^2*z 7*z 8 + 2*p*m*a*z 6*z 8 + 2*p*m*a*z 8*z 10 - 2*p*m*a*z 8*z 14 + 4*p*a^2*z 7*z 8 + 2*p*a*z
    6*z 8 + 2*p*a*z 8*z 10 - 2*p*a*z 8*z 14 - 14*m*a^2*z 1*z 4 - 8*m*a^2*z 4*z 5 + 6*m*a*z 0*z 4 +
    4*m*a*z 1*z 3 + 40*m*a*z 1*z 7 + 8*m*a*z 1*z 11 - 2*m*a*z 3*z 5 + 2*m*a*z 4*z 8 - 34*m*a*z 4*z 9 -
    6*m*a*z 4*z 13 - 18*m*a*z 5*z 7 - 4*m*a*z 5*z 11 - 2*m*(p⁻¹)*z 4*z 5 + 10*m*z 0*z 7 + 8*m*z 0*z 11 -
    18*m*z 1*z 6 + 4*m*z 1*z 10 - 8*m*z 1*z 14 - 8*m*z 1*z 15 - 4*m*z 3*z 8 - 4*m*z 3*z 9 + m*z 3*z 13 -
    6*m*z 5*z 6 - 2*m*z 5*z 10 + 4*m*z 5*z 14 - 2*m*z 5*z 15 - 12*m*z 7*z 8 - 20*m*z 7*z 9 + 2*m*z 7*z
    13 - 6*m*z 8*z 11 - 12*m*z 9*z 11 - m*z 11*z 13 + 72*a^2*(m⁻¹)*z 0*z 3 + 30*a^2*(m⁻¹)*z 0*z 7 +
    32*a^2*(m⁻¹)*z 1*z 6 + 12*a^2*(m⁻¹)*z 3*z 8 + 14*a^2*(m⁻¹)*z 5*z 6 + 2*a^2*(m⁻¹)*z 7*z 8 + 72*a^2*z
    0*z 3 + 30*a^2*z 0*z 7 - 14*a^2*z 1*z 4 + 32*a^2*z 1*z 6 + 12*a^2*z 3*z 8 - 8*a^2*z 4*z 5 + 14*a^2*z
    5*z 6 + 2*a^2*z 7*z 8 + a*(m⁻¹)^2*z 6*z 13 - 6*a*(m⁻¹)*(p⁻¹)*z 3*z 5 + 4*a*(m⁻¹)*(p⁻¹)*z 5*z 7 +
    46*a*(m⁻¹)*z 0*z 6 + 76*a*(m⁻¹)*z 0*z 10 - 4*a*(m⁻¹)*z 0*z 14 - 4*a*(m⁻¹)*z 2*z 13 - 6*a*(m⁻¹)*z 4*z
    13 - 22*a*(m⁻¹)*z 6*z 8 + 18*a*(m⁻¹)*z 6*z 9 + 2*a*(m⁻¹)*z 6*z 13 - 18*a*(m⁻¹)*z 8*z 10 -
    2*a*(m⁻¹)*z 8*z 14 - 6*a*(p⁻¹)*z 3*z 5 + 4*a*(p⁻¹)*z 5*z 7 + 6*a*z 0*z 4 + 46*a*z 0*z 6 + 76*a*z 0*z
    10 - 4*a*z 0*z 14 + 4*a*z 1*z 3 + 40*a*z 1*z 7 + 8*a*z 1*z 11 - 4*a*z 2*z 13 - 2*a*z 3*z 5 + 2*a*z
    4*z 8 - 34*a*z 4*z 9 - 12*a*z 4*z 13 - 18*a*z 5*z 7 - 4*a*z 5*z 11 - 22*a*z 6*z 8 + 18*a*z 6*z 9 +
    a*z 6*z 13 - 18*a*z 8*z 10 - 2*a*z 8*z 14 + (m⁻¹)^2*(p⁻¹)*z 3*z 13 - 2*(m⁻¹)*(p⁻¹)*z 3*z 8 +
    2*(m⁻¹)*(p⁻¹)*z 3*z 13 + 2*(m⁻¹)*(p⁻¹)*z 5*z 6 + (m⁻¹)*z 3*z 13 + 2*(m⁻¹)*z 7*z 13 - (m⁻¹)*z 11*z 13
    - 2*(p⁻¹)*z 3*z 8 + (p⁻¹)*z 3*z 13 - 2*(p⁻¹)*z 4*z 5 + 2*(p⁻¹)*z 5*z 6 + 10*z 0*z 7 + 8*z 0*z 11 -
    18*z 1*z 6 + 4*z 1*z 10 - 8*z 1*z 14 - 8*z 1*z 15 - 4*z 3*z 8 - 4*z 3*z 9 + 2*z 3*z 13 - 6*z 5*z 6 -
    2*z 5*z 10 + 4*z 5*z 14 - 2*z 5*z 15 - 12*z 7*z 8 - 20*z 7*z 9 + 4*z 7*z 13 - 6*z 8*z 11 - 12*z 9*z
    11 - 2*z 11*z 13

theorem read_top1_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 2) = top1_2 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 2]
  simp only [polar,read_f2 d a,read_lift2 d a,lift2,f2,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b1_3 d a,
    read_b1_4 d a, read_b1_6 d a, read_b1_7 d a, read_g1_1 d a, read_g1_2 d a, b1_3, b1_4, b1_6,
    b1_7, g1_1, g1_2]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d a, read_w1_6 d
    a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a, read_w1_13 d a,
    w1_0, w1_1, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_9, w1_10, w1_11, w1_13]
  try simp [rate]
  unfold top1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-8*a^2*z 1*z 4 - 4*a^2*z 4*z 5 + 4*a*z 0*z 4 + 20*a*z 1*z 7 + 8*a*z 1*z 11 - 20*a*z 4*z 9 - 2*a*z 4*z 13
    - 16*a*z 5*z 7 - 4*a*z 5*z 11 + 8*z 0*z 7 + 8*z 0*z 11 + z 3*z 13 - 4*z 7*z 9 + 2*z 7*z 13 - 4*z 9*z
    11 - z 11*z 13) * unit0 +
    (2*m*a*z 5*z 7 + 2*a*z 5*z 7) * unit1

def top1_4 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -72*a^2*(m⁻¹)*z 0*z 3 - 30*a^2*(m⁻¹)*z 0*z 7 - 32*a^2*(m⁻¹)*z 1*z 6 - 12*a^2*(m⁻¹)*z 3*z 8 -
    14*a^2*(m⁻¹)*z 5*z 6 - 2*a^2*(m⁻¹)*z 7*z 8 + 20*a^2*z 1*z 4 + 12*a^2*z 4*z 5 - a*(m⁻¹)^2*z 6*z 13 +
    6*a*(m⁻¹)*(p⁻¹)*z 3*z 5 - 4*a*(m⁻¹)*(p⁻¹)*z 5*z 7 - 46*a*(m⁻¹)*z 0*z 6 - 76*a*(m⁻¹)*z 0*z 10 +
    4*a*(m⁻¹)*z 0*z 14 + 6*a*(m⁻¹)*z 2*z 13 + 2*a*(m⁻¹)*z 4*z 13 + 22*a*(m⁻¹)*z 6*z 8 - 18*a*(m⁻¹)*z 6*z
    9 - a*(m⁻¹)*z 6*z 13 + 18*a*(m⁻¹)*z 8*z 10 + 2*a*(m⁻¹)*z 8*z 14 - 8*a*z 0*z 4 - 40*a*z 1*z 7 - 8*a*z
    1*z 11 - 4*a*z 4*z 8 + 48*a*z 4*z 9 + 2*a*z 4*z 13 + 24*a*z 5*z 7 + 4*a*z 5*z 11 - (m⁻¹)^2*(p⁻¹)*z
    3*z 13 + 2*(m⁻¹)*(p⁻¹)*z 3*z 8 - (m⁻¹)*(p⁻¹)*z 3*z 13 - 2*(m⁻¹)*(p⁻¹)*z 5*z 6 - 4*(m⁻¹)*z 7*z 13 -
    2*(m⁻¹)*z 11*z 13 + 4*(p⁻¹)*z 4*z 5 - 12*z 0*z 7 - 8*z 0*z 11 - 8*z 1*z 10 + 8*z 1*z 14 + 4*z 1*z 15
    + 4*z 5*z 6 + 4*z 5*z 10 - 4*z 5*z 14 + 12*z 7*z 8 + 16*z 7*z 9 - 4*z 7*z 13 + 4*z 8*z 11 + 8*z 9*z
    11 - 2*z 11*z 13

theorem read_top1_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 4) = top1_4 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 4]
  simp only [polar,read_f4 d a,read_lift4 d a,lift4,f4,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b1_3 d a,
    read_b1_4 d a, read_b1_6 d a, read_b1_7 d a, read_g1_1 d a, read_g1_2 d a, b1_3, b1_4, b1_6,
    b1_7, g1_1, g1_2]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d
    a, read_w1_6 d a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a,
    read_w1_13 d a, w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_9, w1_10, w1_11, w1_13]
  try simp [rate]
  unfold top1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (8*a^2*z 1*z 4 + 4*a^2*z 4*z 5 - 4*a*z 0*z 4 - 20*a*z 1*z 7 - 8*a*z 1*z 11 + 20*a*z 4*z 9 - 2*a*z 4*z 13
    + 16*a*z 5*z 7 + 4*a*z 5*z 11 - 8*z 0*z 7 - 8*z 0*z 11 + 4*z 7*z 9 - 2*z 7*z 13 + 4*z 9*z 11 - 2*z
    11*z 13) * unit0

end
end Ericksen.AppendixJ.Transverse
