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

def top2_14 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  1/4*p^2*a^2*(m⁻¹)*z 6^2 - 1/4*p^2*a^2*((m + 1)⁻¹)*z 2^2 + 3*p^2*a^2*z 0*z 8 + 1/4*p^2*a^2*z 2^2 -
    1/2*p^2*a^2*z 2*z 6 + 1/4*p^2*a^2*z 6^2 + p^2*a^2*z 8^2 + 7/4*p*m*a^2*z 4^2 + p*m*a*z 4*z 7 +
    p*m*a*z 4*z 11 + 9/4*p*a^2*(m⁻¹)*z 6^2 - 1/2*p*a^2*((m + 1)⁻¹)*z 2^2 + 3*p*a^2*z 0*z 8 + p*a^2*z 1*z
    5 + 1/4*p*a^2*z 2^2 - 1/2*p*a^2*z 2*z 4 - 1/2*p*a^2*z 2*z 6 + 2*p*a^2*z 3^2 + 2*p*a^2*z 3*z 7 -
    1/4*p*a^2*z 4^2 - 6*p*a^2*z 4*z 6 - 3*p*a^2*z 5^2 + 1/4*p*a^2*z 6^2 - 2*p*a^2*z 7^2 + p*a^2*z 8^2 +
    1/2*p*a*(m⁻¹)*z 1*z 13 + p*a*(m⁻¹)*z 3*z 6 - 3/2*p*a*(m⁻¹)*z 5*z 13 - 2*p*a*((m + 1)⁻¹)*z 2*z 12 +
    p*a*z 0*z 5 - 2*p*a*z 1*z 8 + 1/2*p*a*z 1*z 13 - p*a*z 2*z 3 - p*a*z 2*z 7 - p*a*z 2*z 11 + 2*p*a*z
    2*z 12 + 3*p*a*z 3*z 6 + 4*p*a*z 3*z 10 - p*a*z 4*z 7 - p*a*z 4*z 11 - 2*p*a*z 5*z 8 + p*a*z 5*z 9 -
    3/2*p*a*z 5*z 13 - 4*p*a*z 6*z 7 - 4*p*a*z 6*z 11 - 2*p*a*z 7*z 10 + 5*p*a*z 7*z 14 + 1/2*p*(m⁻¹)*z
    0*z 13 - 1/2*p*(m⁻¹)*z 6*z 16 - 1/2*p*(m⁻¹)*z 13^2 - p*z 0*z 8 + 1/2*p*z 0*z 13 + 1/2*p*z 2*z 16 -
    1/2*p*z 6*z 16 + p*z 8*z 13 - 2*p*z 10*z 14 - 1/2*p*z 13^2 - 1/4*m*a^2*z 4^2 - m*a*z 4*z 7 - m*a*z
    4*z 11 - 1/4*a^2*((m + 1)⁻¹)*z 2^2 + a^2*z 1*z 5 - 1/2*a^2*z 2*z 4 - 1/4*a^2*z 4^2 - 3*a^2*z 5^2 +
    1/2*a*(m⁻¹)*z 1*z 13 + a*(m⁻¹)*z 3*z 6 - 3/2*a*(m⁻¹)*z 5*z 13 + a*z 0*z 5 - 2*a*z 1*z 8 + 1/2*a*z
    1*z 13 - a*z 2*z 3 - a*z 2*z 7 - a*z 2*z 11 + a*z 3*z 6 - a*z 4*z 7 - a*z 4*z 11 - 2*a*z 5*z 8 + a*z
    5*z 9 - 3/2*a*z 5*z 13 - 2*(m⁻¹)^2*z 13^2 + 1/2*(m⁻¹)*z 0*z 13 - 1/2*(m⁻¹)*z 2*z 16 - 2*(m⁻¹)*z 4*z
    16 + (m⁻¹)*z 8*z 13 - 2*(m⁻¹)*z 13^2 + 3*(p⁻¹)*z 5^2 - z 0*z 8 + 1/2*z 0*z 13 + z 4*z 14 - 2*z 4*z
    16 + 3*z 5^2 - 3*z 12^2

theorem read_top2_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 14) = top2_14 m p a z := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 14]
  simp only [polar,read_f14 d a,read_lift14 d a,lift14,f14,Pi.add_apply]
  try simp only [dir_b, dir_t, read_g2_5 d a, g2_5]
  try simp only [Pi.add_apply, read_w2_0 d a, read_w2_2 d a, read_w2_3 d a, read_w2_4 d a, read_w2_5 d a, read_w2_6 d
    a, read_w2_8 d a, read_w2_10 d a, read_w2_12 d a, read_w2_13 d a, read_w2_14 d a, w2_0, w2_2,
    w2_3, w2_4, w2_5, w2_6, w2_8, w2_10, w2_12, w2_13, w2_14]
  try simp [rate]
  unfold top2_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (-1/4*m*a^2*z 4^2 - m*a*z 4*z 7 - m*a*z 4*z 11 - 1/4*a^2*((m + 1)⁻¹)*z 2^2 + a^2*z 1*z 5 - 1/2*a^2*z 2*z
    4 - 1/4*a^2*z 4^2 + 1/2*a*(m⁻¹)*z 1*z 13 + a*(m⁻¹)*z 3*z 6 + a*z 0*z 5 - 2*a*z 1*z 8 + 1/2*a*z 1*z
    13 - a*z 2*z 3 - a*z 2*z 7 - a*z 2*z 11 + a*z 3*z 6 - a*z 4*z 7 - a*z 4*z 11 - 2*a*z 5*z 8 + a*z 5*z
    9 + 1/2*(m⁻¹)*z 0*z 13 - z 0*z 8 + 1/2*z 0*z 13) * unit1

end
end Ericksen.AppendixJ.Transverse
