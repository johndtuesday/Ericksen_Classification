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

def top0_16 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*p*a*z 1*z 8 + 2*p*a*z 5*z 8 - p*a*z 7*z 14 - 1/4*p*(m⁻¹)*z 6^2 + 1/4*p*((m + 1)⁻¹)*z 2^2 - p*z 0*z 8
    - 1/4*p*z 2^2 + 1/2*p*z 2*z 6 - 1/4*p*z 6^2 + 1/2*m*(p⁻¹)*z 4^2 - 3/4*m*z 4^2 - 2*a^2*(m⁻¹)*z 3*z 7
    - 4*a^2*z 4^2 + 4*a*(m⁻¹)*z 1*z 13 + 12*a*(m⁻¹)*z 3*z 6 - 6*a*(m⁻¹)*z 3*z 10 + 4*a*(m⁻¹)*z 3*z 14 +
    a*(m⁻¹)*z 5*z 13 - 2*a*(m⁻¹)*z 6*z 7 + 3*a*(m⁻¹)*z 6*z 11 + 2*a*(m⁻¹)*z 6*z 12 - 2*a*(m⁻¹)*z 7*z 10
    + 4*a*((m + 1)⁻¹)*z 2*z 12 - 2*a*z 1*z 8 + 7*a*z 3*z 4 + 5*a*z 4*z 7 + 9*a*z 4*z 11 + 4*a*z 4*z 12 +
    2*a*z 5*z 8 + 1/2*(m⁻¹)^2*z 6*z 16 + 4*(m⁻¹)*z 0*z 13 + 1/2*(m⁻¹)*z 4*z 16 + 39/2*(m⁻¹)*z 6^2 -
    (m⁻¹)*z 6*z 10 + 3*(m⁻¹)*z 6*z 14 + (m⁻¹)*z 6*z 15 + 1/2*(m⁻¹)*z 6*z 16 - 3*(m⁻¹)*z 8*z 13 + (m⁻¹)*z
    9*z 13 - 6*(m⁻¹)*z 10^2 + 4*(m⁻¹)*z 10*z 14 + 1/2*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - 6*(p⁻¹)*z 1*z 5 +
    (p⁻¹)*z 2*z 4 + 1/2*(p⁻¹)*z 4^2 + 3/4*((m + 1)⁻¹)*z 2^2 - z 0*z 8 - 6*z 1*z 5 - 1/4*z 2^2 + z 2*z 4
    + 1/2*z 2*z 6 + 6*z 3*z 7 + 2*z 3*z 11 + z 3*z 12 + 1/2*z 4^2 - 3/2*z 4*z 6 + 13*z 4*z 10 - 7*z 4*z
    14 + 3*z 4*z 15 + 1/2*z 4*z 16 - 1/4*z 6^2 + 6*z 7*z 11 + 2*z 7*z 12 + 3*z 11*z 12

theorem read_top0_16 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 16) = top0_16 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 16]
  simp only [polar,read_f16 d a,read_lift16 d a,lift16,f16,Pi.add_apply]
  try simp only [show (X (5 : Fin 17) : P) = bx 5 by rfl, dir_b, dir_t, read_b0_5 d a, read_g0_4 d a, b0_5, g0_4]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_10 d a, read_w0_11 d a, read_w0_12 d a,
    read_w0_13 d a, read_w0_14 d a, w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_10,
    w0_11, w0_12, w0_13, w0_14]
  try simp [rate]
  unfold top0_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*a^2*z 4^2 - a*(p⁻¹)*((m + 1)⁻¹)*z 2*z 3 - a*(p⁻¹)*z 3*z 4 - a*((m + 1)⁻¹)*z 2*z 3 + 4*a*((m + 1)⁻¹)*z
    2*z 12 + 2*a*z 4*z 7 + 2*a*z 4*z 11 - (p⁻¹)*((m + 1)⁻¹)*z 2*z 6 - (p⁻¹)*((m + 1)⁻¹)*z 2*z 10 -
    (p⁻¹)*z 4*z 6 - (p⁻¹)*z 4*z 10 - ((m + 1)⁻¹)*z 2*z 6 - ((m + 1)⁻¹)*z 2*z 10) * unit0 +
    (-2*a*z 1*z 8 + 2*a*z 5*z 8 - 1/4*(m⁻¹)*z 6^2 + 1/4*((m + 1)⁻¹)*z 2^2 - z 0*z 8 - 1/4*z 2^2 + 1/2*z 2*z 6
    - 1/4*z 6^2) * unit1 +
    (a*(m⁻¹)*(p⁻¹)*z 2*z 3 + a*(m⁻¹)*z 2*z 3 - 4*a*(m⁻¹)*z 2*z 12 + (m⁻¹)*(p⁻¹)*z 2*z 6 + (m⁻¹)*(p⁻¹)*z 2*z
    10 + (m⁻¹)*z 2*z 6 + (m⁻¹)*z 2*z 10) * unit2

def top0_12 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  1/4*p^2*a^2*(m⁻¹)*z 6^2 - 1/4*p^2*a^2*((m + 1)⁻¹)*z 2^2 + 3*p^2*a^2*z 0*z 8 + 1/4*p^2*a^2*z 2^2 -
    1/2*p^2*a^2*z 2*z 6 + 1/4*p^2*a^2*z 6^2 - p^2*a^2*z 8^2 - 1/4*p*m*a^2*z 4^2 + p*m*a*z 4*z 7 +
    p*m*a*z 4*z 11 + 4*p*a^2*(m⁻¹)*z 3^2 + 2*p*a^2*(m⁻¹)*z 3*z 7 + 1/4*p*a^2*(m⁻¹)*z 6^2 - 1/2*p*a^2*((m
    + 1)⁻¹)*z 2^2 + 3*p*a^2*z 0*z 8 + 5*p*a^2*z 1*z 5 + 1/4*p*a^2*z 2^2 - 1/2*p*a^2*z 2*z 4 -
    1/2*p*a^2*z 2*z 6 + 4*p*a^2*z 3^2 + 2*p*a^2*z 3*z 7 - 1/4*p*a^2*z 4^2 + 2*p*a^2*z 5^2 + 1/4*p*a^2*z
    6^2 - p*a^2*z 8^2 + 5/2*p*a*(m⁻¹)*z 1*z 13 + 3*p*a*(m⁻¹)*z 3*z 6 + 6*p*a*(m⁻¹)*z 3*z 10 +
    2*p*a*(m⁻¹)*z 5*z 13 + 2*p*a*(m⁻¹)*z 6*z 7 - 3*p*a*(m⁻¹)*z 6*z 11 - 2*p*a*(m⁻¹)*z 6*z 12 +
    2*p*a*(m⁻¹)*z 7*z 10 + 7*p*a*z 0*z 5 + 4*p*a*z 1*z 8 + 5/2*p*a*z 1*z 13 + p*a*z 2*z 3 + p*a*z 2*z 7
    + 2*p*a*z 2*z 11 + 4*p*a*z 2*z 12 + 3*p*a*z 3*z 6 + 6*p*a*z 3*z 10 - 5*p*a*z 3*z 14 + p*a*z 4*z 7 +
    p*a*z 4*z 11 - 4*p*a*z 5*z 8 + 3*p*a*z 5*z 9 + 2*p*a*z 5*z 13 + 2*p*a*z 6*z 7 - 3*p*a*z 6*z 11 -
    2*p*a*z 6*z 12 + 2*p*a*z 7*z 10 - 1/2*p*(m⁻¹)^2*z 6*z 16 + 1/2*p*(m⁻¹)^2*z 13^2 + 5/2*p*(m⁻¹)*z 0*z
    13 + 1/2*p*(m⁻¹)*z 2*z 16 - 1/4*p*(m⁻¹)*z 6^2 - p*(m⁻¹)*z 6*z 10 + p*(m⁻¹)*z 6*z 14 - p*(m⁻¹)*z 6*z
    15 - p*(m⁻¹)*z 6*z 16 + p*(m⁻¹)*z 9*z 13 + 2*p*(m⁻¹)*z 10^2 + p*(m⁻¹)*z 13^2 + 1/4*p*((m + 1)⁻¹)*z
    2^2 + 4*p*z 0*z 8 + 5/2*p*z 0*z 13 - 1/4*p*z 2^2 + 1/2*p*z 2*z 6 + p*z 2*z 10 - p*z 2*z 14 + p*z 2*z
    15 + 1/2*p*z 2*z 16 - 1/4*p*z 6^2 - p*z 6*z 10 + p*z 6*z 14 - p*z 6*z 15 - 1/2*p*z 6*z 16 - 2*p*z
    8^2 + 4*p*z 8*z 9 + p*z 9*z 13 + 2*p*z 10^2 + 1/2*p*z 13^2 - 1/4*m*a^2*z 4^2 + m*a*z 4*z 7 + m*a*z
    4*z 11 + 45/4*m*z 4^2 + 12*a^2*(m⁻¹)*z 3^2 - 1/4*a^2*((m + 1)⁻¹)*z 2^2 + 5*a^2*z 1*z 5 - 1/2*a^2*z
    2*z 4 + 4*a^2*z 3^2 + 2*a^2*z 3*z 7 - 1/4*a^2*z 4^2 + 2*a^2*z 5^2 - 3/2*a*(m⁻¹)*z 1*z 13 +
    21*a*(m⁻¹)*z 3*z 6 + 24*a*(m⁻¹)*z 3*z 10 - 4*a*((m + 1)⁻¹)*z 2*z 12 + 7*a*z 0*z 5 + 4*a*z 1*z 8 +
    5/2*a*z 1*z 13 + a*z 2*z 3 + a*z 2*z 7 + 2*a*z 2*z 11 + 4*a*z 2*z 12 - 39*a*z 3*z 4 + 3*a*z 3*z 6 +
    6*a*z 3*z 10 + 2*a*z 4*z 7 - 22*a*z 4*z 11 - 16*a*z 4*z 12 - 4*a*z 5*z 8 + 3*a*z 5*z 9 + 2*a*z 5*z
    13 + 2*a*z 6*z 7 - 3*a*z 6*z 11 - 2*a*z 6*z 12 + 2*a*z 7*z 10 - 3/2*(m⁻¹)*z 0*z 13 + 1/2*(m⁻¹)*z 2*z
    16 - 5/2*(m⁻¹)*z 4*z 16 + 12*(m⁻¹)*z 6^2 + 24*(m⁻¹)*z 6*z 10 - 1/2*(m⁻¹)*z 6*z 16 + (m⁻¹)*z 8*z 13 +
    12*(m⁻¹)*z 10^2 + 1/2*(m⁻¹)*z 13^2 + 1/4*((m + 1)⁻¹)*z 2^2 + 4*z 0*z 8 + 5/2*z 0*z 13 - 1/4*z 2^2 +
    1/2*z 2*z 6 + z 2*z 10 - z 2*z 14 + z 2*z 15 + 1/2*z 2*z 16 - 10*z 3^2 - 16*z 3*z 11 - 9*z 3*z 12 -
    73/2*z 4*z 6 - 29*z 4*z 10 + 5*z 4*z 14 - 5*z 4*z 15 - 5/2*z 4*z 16 - 1/4*z 6^2 - z 6*z 10 + z 6*z
    14 - z 6*z 15 - 1/2*z 6*z 16 - 2*z 8^2 + 4*z 8*z 9 + z 9*z 13 + 2*z 10^2 - 4*z 11^2 - 9*z 11*z 12 -
    5*z 12^2 + 1/2*z 13^2

theorem read_top0_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 12) = top0_12 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 12]
  simp only [polar,read_f12 d a,read_lift12 d a,lift12,f12,Pi.add_apply]
  try simp only [show (X (5 : Fin 17) : P) = bx 5 by rfl, dir_b, dir_t, read_b0_5 d a, read_g0_4 d a, b0_5, g0_4]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_12 d a, read_w0_13 d a, w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9,
    w0_10, w0_11, w0_12, w0_13]
  try simp [rate]
  unfold top0_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-p*a^2*z 4^2 - p*a*((m + 1)⁻¹)*z 2*z 3 + 2*p*a*((m + 1)⁻¹)*z 2*z 12 + p*a*z 4*z 7 + p*a*z 4*z 11 - p*((m
    + 1)⁻¹)*z 2*z 6 - p*((m + 1)⁻¹)*z 2*z 10 + a^2*z 4^2 - a*((m + 1)⁻¹)*z 2*z 3 - 2*a*((m + 1)⁻¹)*z 2*z
    12 - 9*a*z 3*z 4 - a*z 4*z 7 - a*z 4*z 11 - ((m + 1)⁻¹)*z 2*z 6 - ((m + 1)⁻¹)*z 2*z 10 - 9*z 4*z 6 -
    9*z 4*z 10) * unit0 +
    (p*a*(m⁻¹)*z 2*z 3 - 2*p*a*(m⁻¹)*z 2*z 12 + p*(m⁻¹)*z 2*z 6 + p*(m⁻¹)*z 2*z 10 + a*(m⁻¹)*z 2*z 3 +
    2*a*(m⁻¹)*z 2*z 12 + (m⁻¹)*z 2*z 6 + (m⁻¹)*z 2*z 10) * unit2

end
end Ericksen.AppendixJ.Transverse
