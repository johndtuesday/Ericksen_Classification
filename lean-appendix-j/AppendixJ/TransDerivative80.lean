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

theorem read_q80 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (condition s u 0)) = q80 m p a z := by
  have f := Normal.forcing d.spec a
  rw [radial_second a z (along f 1) (grade_first _ _),shift_eq d.spec]
  simp only [row7 d.spec f,profile,Pivot.first,delta,d.em,d.eh,d.ep,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [polar,read_q7 d a,q7,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, show (X (15 : Fin 17) : P) = tx
    0 by rfl, show (X (16 : Fin 17) : P) = tx 1 by rfl, dir_b, dir_t, read_b1_3 d a, read_b1_4 d a,
    read_b1_6 d a, read_b1_7 d a, read_g1_1 d a, read_g1_2 d a, read_g1_3 d a, read_g1_5 d a,
    read_n1_0 d a, read_n1_1 d a, b1_3, b1_4, b1_6, b1_7, g1_1, g1_2, g1_3, g1_5, n1_0, n1_1]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d
    a, read_w1_6 d a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a,
    read_w1_12 d a, read_w1_13 d a, read_w1_14 d a, read_w1_15 d a, read_w1_16 d a, w1_0, w1_1,
    w1_2, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_9, w1_10, w1_11, w1_12, w1_13, w1_14, w1_15, w1_16]
  try simp [rate]
  unfold q80
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*p*m*a^3*z 4*z 8 + 8*p*m*a^2*z 7*z 8 + 8*p*m*a^2*z 8*z 11 - 8*p*a^3*z 2*z 8 - 4*p*a^3*z 6*z 8 +
    8*m*a^3*z 4*z 8 - 8*m*a^2*(p⁻¹)*z 4*z 5 - 16*m*a^2*z 4*z 5 + 8*m*a^2*z 7*z 8 + 8*m*a^2*z 8*z 11 -
    8*m*a*(p⁻¹)*z 5*z 7 - 8*m*a*(p⁻¹)*z 5*z 11 - 16*m*a*z 5*z 7 - 16*m*a*z 5*z 11 - 8*a^3*z 2*z 8 -
    8*a^3*z 3*z 5 - 4*a^3*z 6*z 8 - 8*a^2*(p⁻¹)*z 4*z 5 - 4*a^2*(p⁻¹)*z 5*z 6 + 4*a^2*z 3*z 13 - 8*a^2*z
    4*z 5 - 12*a^2*z 5*z 6 - 8*a^2*z 5*z 10 + 8*a^2*z 7*z 13 + 8*a*(p⁻¹)*z 2*z 8 - 4*a*(p⁻¹)*z 2*z 13 -
    8*a*(p⁻¹)*z 5*z 7 - 8*a*(p⁻¹)*z 5*z 11 + 4*a*z 0*z 16 + 8*a*z 2*z 8 - 4*a*z 2*z 13 - 34*a*z 4*z 13 -
    8*a*z 5*z 7 - 8*a*z 5*z 11 - 12*a*z 6*z 13 - 4*a*z 8*z 16 + 12*a*z 10*z 13 - 2*a*z 13*z 14 - 16*z
    7*z 13 - 20*z 11*z 13) * unit0 +
    (4*a^2*(m⁻¹)*z 5*z 6 + 8*a^2*z 5*z 6) * unit1 +
    (8*p*a^3*(m⁻¹)*z 2*z 8 + 8*a^3*(m⁻¹)*z 2*z 8 + 8*a^3*(m⁻¹)*z 3*z 5 - 8*a^2*(m⁻¹)*z 4*z 5 + 8*a^2*(m⁻¹)*z
    5*z 6 + 8*a^2*(m⁻¹)*z 5*z 10 - 8*a*(m⁻¹)*(p⁻¹)*z 2*z 8 - 8*a*(m⁻¹)*z 2*z 8 - 8*a*(m⁻¹)*z 5*z 7 -
    8*a*(m⁻¹)*z 5*z 11) * unit2

end
end Ericksen.AppendixJ.Transverse
