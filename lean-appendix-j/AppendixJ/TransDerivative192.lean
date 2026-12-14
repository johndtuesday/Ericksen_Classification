import AppendixJ.TransTerminal1
import AppendixJ.TransTerminal2
import AppendixJ.TransConditions1
import AppendixJ.TransConditions2
import AppendixJ.PolarMotion
import AppendixJ.TransForms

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

theorem read_q192 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 2 (condition s u 37)) = q192 m p a z := by
  have f := Normal.forcing d.spec a
  rw [radial_second a z (along f 2) Polar.grade37,shift_eq d.spec]
  rw [Pencil.read_v44 d]
  unfold Pencil.v44
  simp only [polar,read_q44 d a,q44,Pi.add_apply]
  try simp only [show (X (5 : Fin 17) : P) = bx 5 by rfl, show (X (8 : Fin 17) : P) = bx 8 by rfl, dir_b, dir_t,
    read_g2_4 d a, g2_4]
  try simp [quad_y,labelPart,labelIndex,finProdFinEquiv]
  try simp only [Pi.add_apply, read_w2_0 d a, read_w2_1 d a, read_w2_2 d a, read_w2_3 d a, read_w2_4 d a, read_w2_5 d
    a, read_w2_6 d a, read_w2_7 d a, read_w2_8 d a, read_w2_9 d a, read_w2_10 d a, read_w2_11 d a,
    read_w2_12 d a, read_w2_13 d a, read_w2_14 d a, read_w2_15 d a, read_w2_16 d a, w2_0, w2_1,
    w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w2_8, w2_9, w2_10, w2_11, w2_12, w2_13, w2_14, w2_15, w2_16]
  try simp [rate]
  unfold q192
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*p^2*a^3*(m⁻¹)*((m + 1)⁻¹)*z 5*z 6 + 2*p^2*a^3*((m + 1)⁻¹)*z 2*z 5 - 4*p^2*a^3*((m + 1)⁻¹)*z 5*z 6 -
    2*p^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 + 2*p^2*a^2*((m + 1)⁻¹)*z 2*z 8 - p^2*a^2*((m + 1)⁻¹)*z 2*z 13 -
    4*p^2*a^2*((m + 1)⁻¹)*z 6*z 8 + 2*p*a^3*((m + 1)⁻¹)*z 2*z 5 - 18*p*a^3*((m + 1)⁻¹)*z 4*z 5 -
    6*p*a^3*((m + 1)⁻¹)*z 5*z 6 + 2*p*a^2*((m + 1)⁻¹)*z 2*z 8 - p*a^2*((m + 1)⁻¹)*z 2*z 13 -
    18*p*a^2*((m + 1)⁻¹)*z 4*z 8 - 6*p*a^2*((m + 1)⁻¹)*z 6*z 8 - p*a^2*z 4*z 13 + 2*p*a*(m⁻¹)*((m +
    1)⁻¹)*z 5*z 6 - 2*p*a*((m + 1)⁻¹)*z 2*z 5 + 4*p*a*((m + 1)⁻¹)*z 5*z 6 - 2*p*a*z 7*z 13 - 2*p*a*z
    11*z 13 + 2*p*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 - 2*p*((m + 1)⁻¹)*z 2*z 8 + 4*p*((m + 1)⁻¹)*z 6*z 8 +
    2*a^3*(m⁻¹)*((m + 1)⁻¹)*z 5*z 6 - 18*a^3*((m + 1)⁻¹)*z 4*z 5 - 2*a^3*((m + 1)⁻¹)*z 5*z 6 +
    2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 - 18*a^2*((m + 1)⁻¹)*z 4*z 8 - 2*a^2*((m + 1)⁻¹)*z 6*z 8 + a^2*z 4*z
    13 - 2*a*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5*z 6 + 18*a*(p⁻¹)*((m + 1)⁻¹)*z 4*z 5 + 2*a*(p⁻¹)*((m + 1)⁻¹)*z
    5*z 6 - 2*a*((m + 1)⁻¹)*z 2*z 5 + 18*a*((m + 1)⁻¹)*z 4*z 5 + 6*a*((m + 1)⁻¹)*z 5*z 6 -
    2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 6*z 8 + 18*(p⁻¹)*((m + 1)⁻¹)*z 4*z 8 + 2*(p⁻¹)*((m + 1)⁻¹)*z 6*z 8 -
    (p⁻¹)*z 4*z 13 - 2*((m + 1)⁻¹)*z 2*z 8 + 18*((m + 1)⁻¹)*z 4*z 8 + 6*((m + 1)⁻¹)*z 6*z 8 - 21*z 4*z
    13) * unit0 +
    (2*a^2*(m⁻¹)*z 3*z 5 + 4*a^2*z 3*z 5 - 4*a^2*z 5*z 7 - 2*a*(m⁻¹)^2*((m + 1)⁻¹)*z 5*z 6 + 2*a*(m⁻¹)^2*z
    5*z 6 + 2*a*(m⁻¹)*((m + 1)⁻¹)*z 2*z 5 - 6*a*(m⁻¹)*((m + 1)⁻¹)*z 5*z 6 - 2*a*(m⁻¹)*z 2*z 5 -
    3*a*(m⁻¹)*z 3*z 13 + 6*a*(m⁻¹)*z 5*z 6 + 2*a*(m⁻¹)*z 5*z 10 + 2*a*(m⁻¹)*z 7*z 13 + 2*a*((m + 1)⁻¹)*z
    2*z 5 - 4*a*((m + 1)⁻¹)*z 5*z 6 + 4*a*z 2*z 5 + 6*a*z 3*z 8 - 3*a*z 3*z 13 + 4*a*z 5*z 6 + 4*a*z 5*z
    14 - 4*a*z 7*z 8 + 2*a*z 7*z 13 - 2*(m⁻¹)^2*((m + 1)⁻¹)*z 6*z 8 + 2*(m⁻¹)^2*z 6*z 8 + 2*(m⁻¹)*((m +
    1)⁻¹)*z 2*z 8 - 6*(m⁻¹)*((m + 1)⁻¹)*z 6*z 8 - 2*(m⁻¹)*z 2*z 8 + 4*(m⁻¹)*z 6*z 8 - (m⁻¹)*z 6*z 13 -
    (m⁻¹)*z 10*z 13 + 4*((m + 1)⁻¹)*z 2*z 8 - 4*((m + 1)⁻¹)*z 6*z 8 - 2*z 2*z 8 + z 2*z 13 + 2*z 6*z 8 -
    z 6*z 13 + 2*z 8*z 10 - z 10*z 13) * unit1 +
    (2*p^2*a^3*(m⁻¹)^2*z 5*z 6 - 2*p^2*a^3*(m⁻¹)*z 2*z 5 + 4*p^2*a^3*(m⁻¹)*z 5*z 6 + 2*p^2*a^2*(m⁻¹)^2*z 6*z
    8 - 2*p^2*a^2*(m⁻¹)*z 2*z 8 + p^2*a^2*(m⁻¹)*z 2*z 13 + 4*p^2*a^2*(m⁻¹)*z 6*z 8 - 2*p*a^3*(m⁻¹)*z 2*z
    5 + 18*p*a^3*(m⁻¹)*z 4*z 5 + 6*p*a^3*(m⁻¹)*z 5*z 6 - 2*p*a^2*(m⁻¹)*z 2*z 8 + p*a^2*(m⁻¹)*z 2*z 13 +
    18*p*a^2*(m⁻¹)*z 4*z 8 + 6*p*a^2*(m⁻¹)*z 6*z 8 - 2*p*a*(m⁻¹)^2*z 5*z 6 + 2*p*a*(m⁻¹)*z 2*z 5 -
    4*p*a*(m⁻¹)*z 5*z 6 - 2*p*(m⁻¹)^2*z 6*z 8 + 2*p*(m⁻¹)*z 2*z 8 - 4*p*(m⁻¹)*z 6*z 8 - 2*a^3*(m⁻¹)^2*z
    5*z 6 + 18*a^3*(m⁻¹)*z 4*z 5 + 2*a^3*(m⁻¹)*z 5*z 6 - 2*a^2*(m⁻¹)^2*z 6*z 8 + 18*a^2*(m⁻¹)*z 4*z 8 +
    2*a^2*(m⁻¹)*z 6*z 8 + 2*a*(m⁻¹)^2*(p⁻¹)*z 5*z 6 - 18*a*(m⁻¹)*(p⁻¹)*z 4*z 5 - 2*a*(m⁻¹)*(p⁻¹)*z 5*z 6
    + 2*a*(m⁻¹)*z 2*z 5 - 18*a*(m⁻¹)*z 4*z 5 - 6*a*(m⁻¹)*z 5*z 6 + 2*(m⁻¹)^2*(p⁻¹)*z 6*z 8 -
    18*(m⁻¹)*(p⁻¹)*z 4*z 8 - 2*(m⁻¹)*(p⁻¹)*z 6*z 8 + 2*(m⁻¹)*z 2*z 8 - 18*(m⁻¹)*z 4*z 8 - 6*(m⁻¹)*z 6*z
    8) * unit2

end
end Ericksen.AppendixJ.Transverse
