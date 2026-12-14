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

def top0_4 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  8*p*a^2*(m⁻¹)^2*z 6*z 8 + 10*p*a^2*(m⁻¹)*z 6*z 8 + 8*a^2*(m⁻¹)^2*z 6*z 8 - 18*a^2*(m⁻¹)*z 0*z 4 +
    34*a^2*(m⁻¹)*z 1*z 3 + 8*a^2*(m⁻¹)*z 1*z 7 + 28*a^2*(m⁻¹)*z 3*z 5 + 6*a^2*(m⁻¹)*z 4*z 8 +
    8*a^2*(m⁻¹)*z 5*z 7 + 8*a^2*(m⁻¹)*z 6*z 8 + 16*a*(m⁻¹)^2*z 3*z 13 + 3*a*(m⁻¹)^2*z 7*z 13 -
    2*a*(m⁻¹)*(p⁻¹)*z 4*z 5 + 44*a*(m⁻¹)*z 0*z 3 + 12*a*(m⁻¹)*z 0*z 7 + 36*a*(m⁻¹)*z 0*z 11 +
    24*a*(m⁻¹)*z 0*z 12 + 22*a*(m⁻¹)*z 1*z 6 + 32*a*(m⁻¹)*z 1*z 10 - 8*a*(m⁻¹)*z 1*z 14 - 22*a*(m⁻¹)*z
    3*z 8 + 24*a*(m⁻¹)*z 3*z 9 + 16*a*(m⁻¹)*z 3*z 13 + 12*a*(m⁻¹)*z 5*z 6 + 22*a*(m⁻¹)*z 5*z 10 +
    8*a*(m⁻¹)*z 5*z 14 - 2*a*(m⁻¹)*z 7*z 8 + 4*a*(m⁻¹)*z 7*z 9 + 3*a*(m⁻¹)*z 7*z 13 - 10*a*(m⁻¹)*z 8*z
    11 + 10*a*(m⁻¹)*z 8*z 12 + 4*a*z 4*z 5 + 4*(m⁻¹)^2*z 0*z 16 - (m⁻¹)^2*z 6*z 13 - (m⁻¹)^2*z 8*z 16 +
    (m⁻¹)^2*z 10*z 13 - 4*(m⁻¹)*(p⁻¹)*z 3*z 5 - 2*(m⁻¹)*(p⁻¹)*z 5*z 11 - 2*(m⁻¹)*(p⁻¹)*z 5*z 12 +
    22*(m⁻¹)*z 0*z 6 + 32*(m⁻¹)*z 0*z 10 - 8*(m⁻¹)*z 0*z 14 + 8*(m⁻¹)*z 0*z 15 + 4*(m⁻¹)*z 0*z 16 -
    2*(m⁻¹)*z 4*z 13 - 10*(m⁻¹)*z 6*z 8 + 22*(m⁻¹)*z 6*z 9 - (m⁻¹)*z 6*z 13 - 12*(m⁻¹)*z 8*z 10 +
    2*(m⁻¹)*z 8*z 14 - 2*(m⁻¹)*z 8*z 15 - (m⁻¹)*z 8*z 16 + 16*(m⁻¹)*z 9*z 10 + (m⁻¹)*z 10*z 13 - 8*z 0*z
    4 + 24*z 1*z 7 + 16*z 1*z 11 + 4*z 4*z 8 - 16*z 4*z 9 - 2*z 4*z 13 + 8*z 5*z 11

theorem read_top0_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 4) = top0_4 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 4]
  simp only [polar,read_f4 d a,read_lift4 d a,lift4,f4,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b0_3 d a,
    read_b0_4 d a, read_b0_6 d a, read_b0_7 d a, read_g0_1 d a, read_g0_2 d a, b0_3, b0_4, b0_6,
    b0_7, g0_1, g0_2]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_13 d a, w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9, w0_10, w0_11, w0_13]
  try simp [rate]
  unfold top0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-2*a*(m⁻¹)*z 3*z 8) * unit1

def top1_6 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  4*p*m*a^2*z 7*z 8 + 2*p*m*a*z 6*z 8 + 2*p*m*a*z 8*z 10 - 2*p*m*a*z 8*z 14 - 22*m*a^2*z 1*z 4 -
    12*m*a^2*z 4*z 5 - 14*m*a*z 0*z 4 + 4*m*a*z 1*z 3 + 12*m*a*z 1*z 7 - 8*m*a*z 1*z 11 - 2*m*a*z 3*z 5
    + 10*m*a*z 4*z 8 - 30*m*a*z 4*z 9 - 12*m*a*z 4*z 13 - 10*m*a*z 5*z 7 - 8*m*a*z 5*z 11 - 2*m*(p⁻¹)*z
    4*z 5 - 6*m*z 0*z 7 - 8*m*z 0*z 11 - 18*m*z 1*z 6 + 4*m*z 1*z 10 - 8*m*z 1*z 14 - 8*m*z 1*z 15 -
    4*m*z 3*z 8 - 4*m*z 3*z 9 + m*z 3*z 13 - 6*m*z 5*z 6 - 2*m*z 5*z 10 + 4*m*z 5*z 14 - 2*m*z 5*z 15 -
    4*m*z 7*z 8 - 24*m*z 7*z 9 - 4*m*z 7*z 13 + 2*m*z 8*z 11 - 16*m*z 9*z 11 - 7*m*z 11*z 13 + 48*a^2*z
    0*z 3 + 40*a^2*z 1*z 6 + 8*a^2*z 3*z 8 + 20*a^2*z 5*z 6 + 10*a*(m⁻¹)*z 6*z 13 + 56*a*z 0*z 6 +
    32*a*z 0*z 10 - 12*a*z 4*z 13 - 28*a*z 6*z 8 + 24*a*z 6*z 9 + 10*a*z 6*z 13 - 8*a*z 8*z 10 + z 3*z
    13 - 4*z 7*z 13 - 7*z 11*z 13

theorem read_top1_6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 6) = top1_6 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 6]
  simp only [polar,read_f6 d a,read_lift6 d a,lift6,f6,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, dir_b, dir_t, read_b1_3 d a,
    read_b1_4 d a, read_b1_6 d a, read_b1_7 d a, read_g1_1 d a, read_g1_2 d a, b1_3, b1_4, b1_6,
    b1_7, g1_1, g1_2]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d
    a, read_w1_6 d a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a,
    read_w1_13 d a, w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_9, w1_10, w1_11, w1_13]
  try simp [rate]
  unfold top1_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-6*a*z 4*z 13 + z 3*z 13 - 2*z 7*z 13 - 5*z 11*z 13) * unit0 +
    (2*m*a*z 5*z 7) * unit1

end
end Ericksen.AppendixJ.Transverse
