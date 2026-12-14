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

theorem read_q79 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 0 (condition s u 0)) = q79 m p a z := by
  have f := Normal.forcing d.spec a
  rw [radial_second a z (along f 0) (grade_first _ _),shift_eq d.spec]
  simp only [row7 d.spec f,profile,Pivot.first,delta,d.em,d.eh,d.ep,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [polar,read_q7 d a,q7,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, show (X (15 : Fin 17) : P) = tx
    0 by rfl, show (X (16 : Fin 17) : P) = tx 1 by rfl, dir_b, dir_t, read_b0_3 d a, read_b0_4 d a,
    read_b0_6 d a, read_b0_7 d a, read_g0_1 d a, read_g0_2 d a, read_g0_3 d a, read_g0_5 d a,
    read_n0_0 d a, read_n0_1 d a, b0_3, b0_4, b0_6, b0_7, g0_1, g0_2, g0_3, g0_5, n0_0, n0_1]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_12 d a, read_w0_13 d a, read_w0_14 d a, read_w0_15 d a, read_w0_16 d a, w0_0, w0_1,
    w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9, w0_10, w0_11, w0_12, w0_13, w0_14, w0_15, w0_16]
  try simp [rate]
  unfold q79
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*p*m*a^2*z 4*z 8 + 8*p*m*a*z 7*z 8 + 8*p*m*a*z 8*z 11 - 8*p*a^3*z 2*z 5 + 4*p*a^3*z 5*z 6 +
    2*p*a^2*(m⁻¹)*z 6*z 13 - 4*p*a^2*z 2*z 13 + 4*p*a^2*z 6*z 8 + 2*p*a^2*z 6*z 13 - 8*a^3*z 2*z 5 -
    8*a^3*z 3*z 8 + 4*a^3*z 5*z 6 + 2*a^2*(m⁻¹)*z 6*z 13 - 4*a^2*z 2*z 13 + 8*a^2*z 3*z 5 + 20*a^2*z 4*z
    13 - 4*a^2*z 6*z 8 + 2*a^2*z 6*z 13 - 8*a^2*z 8*z 10 + 8*a*(p⁻¹)*z 2*z 5 + 16*a*z 1*z 6 - 4*a*z 1*z
    16 + 8*a*z 2*z 5 + 24*a*z 3*z 8 - 32*a*z 3*z 9 - 4*a*z 3*z 13 + 8*a*z 5*z 6 + 8*a*z 5*z 10 - 4*a*z
    5*z 16 - 4*a*z 7*z 13 - 4*a*z 11*z 13 + 2*a*z 12*z 13 - 16*z 0*z 6 - 16*z 0*z 10 - 4*z 2*z 13 + 6*z
    4*z 13 + 8*z 6*z 8 - 32*z 6*z 9 - 4*z 6*z 13 + 8*z 8*z 10 - 32*z 9*z 10 - 4*z 10*z 13) * unit0 +
    (8*p*a^3*(m⁻¹)*z 2*z 5 - 8*p*a^3*(m⁻¹)*z 3*z 8 + 8*p*a^2*(m⁻¹)*z 4*z 8 - 8*p*a^2*(m⁻¹)*z 6*z 8 -
    8*p*a^2*(m⁻¹)*z 8*z 10 + 8*p*a*(m⁻¹)*z 7*z 8 + 8*p*a*(m⁻¹)*z 8*z 11 + 8*a^3*(m⁻¹)*z 2*z 5 -
    8*a*(m⁻¹)*(p⁻¹)*z 2*z 5 - 8*a*(m⁻¹)*z 2*z 5) * unit2

end
end Ericksen.AppendixJ.Transverse
