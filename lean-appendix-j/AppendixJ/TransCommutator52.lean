import AppendixJ.TransTerminal1
import AppendixJ.TransTerminal2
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

theorem read_q52 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (defect (metric s u) 0 1 (tx 0)) = q52 m p a z := by
  have f := Normal.forcing d.spec a
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    radial_second a z (along f 0) (grade_last _ 1 0),
    radial_second a z (along f 1) (grade_last _ 0 0),shift_eq d.spec,shift_eq d.spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,quad_mul,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,base_b,var_b,quad_b,last_base f,polar,
    read_n1_0 d a,read_n0_0 d a,read_e0_0 d a,read_e1_0 d a,read_e2_0 d a,
    n0_0,n1_0,e0_0,e1_0,e2_0,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (7 : Fin
    17) : P) = bx 7 by rfl, show (X (15 : Fin 17) : P) = tx 0 by rfl, show (X (16 : Fin 17) : P) =
    tx 1 by rfl, dir_b, dir_t, read_b0_3 d a, read_b0_4 d a, read_b0_7 d a, read_g0_1 d a, read_g0_2
    d a, read_g0_3 d a, read_g0_5 d a, read_n0_0 d a, read_n0_1 d a, b0_3, b0_4, b0_7, g0_1, g0_2,
    g0_3, g0_5, n0_0, n0_1]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_1 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d
    a, read_w0_6 d a, read_w0_7 d a, read_w0_8 d a, read_w0_9 d a, read_w0_10 d a, read_w0_11 d a,
    read_w0_12 d a, read_w0_13 d a, read_w0_14 d a, read_w0_15 d a, read_w0_16 d a, w0_0, w0_1,
    w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_9, w0_10, w0_11, w0_12, w0_13, w0_14, w0_15, w0_16]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (15 : Fin
    17) : P) = tx 0 by rfl, dir_b, dir_t, read_b1_3 d a, read_b1_4 d a, read_g1_1 d a, read_g1_2 d
    a, read_n1_0 d a, b1_3, b1_4, g1_1, g1_2, n1_0]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d
    a, read_w1_6 d a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a,
    read_w1_13 d a, read_w1_14 d a, read_w1_15 d a, w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7,
    w1_8, w1_9, w1_10, w1_11, w1_13, w1_14, w1_15]
  simp [rate,base_b,var_b,quad_b,cylinderPoint,cylinderPolynomials]
  unfold q52
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-8*p*a^3*((m + 1)⁻¹)*z 2*z 5 + 8*p*a^3*((m + 1)⁻¹)*z 3*z 8 - 8*p*a^2*((m + 1)⁻¹)*z 4*z 8 + 8*p*a^2*((m +
    1)⁻¹)*z 6*z 8 + 8*p*a^2*((m + 1)⁻¹)*z 8*z 10 + 8*p*a^2*z 4*z 8 - 8*p*a*((m + 1)⁻¹)*z 7*z 8 -
    8*p*a*((m + 1)⁻¹)*z 8*z 11 + 8*p*a*z 7*z 8 + 8*p*a*z 8*z 11 - 8*a^3*((m + 1)⁻¹)*z 2*z 5 +
    4*a^2*(p⁻¹)*z 3*z 5 - 12*a^2*z 1*z 3 + 4*a^2*z 3*z 5 + 3*a^2*z 4*z 13 + 8*a*(p⁻¹)*((m + 1)⁻¹)*z 2*z
    5 + 4*a*(p⁻¹)*z 5*z 6 + 4*a*(p⁻¹)*z 5*z 10 + 8*a*((m + 1)⁻¹)*z 2*z 5 - 12*a*z 0*z 3 - 16*a*z 1*z 6 -
    12*a*z 1*z 10 - 4*a*z 3*z 9 - 2*a*z 3*z 13 + 4*a*z 5*z 6 + 4*a*z 5*z 10 + 3*a*z 7*z 13 + 3*a*z 11*z
    13 - 8*z 0*z 6 - 8*z 0*z 10 + z 2*z 13 + 4*z 6*z 8 - 4*z 6*z 9 - 2*z 6*z 13 + 4*z 8*z 10 - 4*z 9*z
    10 - 2*z 10*z 13) * unit0 +
    (-2*m*a^2*z 4*z 8 - 2*m*a*z 7*z 8 - 2*m*a*z 8*z 11 - a^2*z 4*z 8 - a^2*z 5*z 7 - 2*a*z 1*z 14 - 2*a*z 3*z
    8 - a*z 5*z 6 - a*z 5*z 10 + 4*a*z 5*z 14 - 3*a*z 7*z 8 - 3*a*z 8*z 11 + 4*a*z 8*z 12 - 1/2*(m⁻¹)*z
    6*z 13 - z 0*z 14 + 1/2*z 2*z 13 - 1/2*z 6*z 13 - z 8*z 10) * unit1 +
    (8*p*a^3*(m⁻¹)*z 2*z 5 - 8*p*a^3*(m⁻¹)*z 3*z 8 + 8*p*a^2*(m⁻¹)*z 4*z 8 - 8*p*a^2*(m⁻¹)*z 6*z 8 -
    8*p*a^2*(m⁻¹)*z 8*z 10 + 8*p*a*(m⁻¹)*z 7*z 8 + 8*p*a*(m⁻¹)*z 8*z 11 + 8*a^3*(m⁻¹)*z 2*z 5 -
    8*a*(m⁻¹)*(p⁻¹)*z 2*z 5 - 8*a*(m⁻¹)*z 2*z 5) * unit2

end
end Ericksen.AppendixJ.Transverse
