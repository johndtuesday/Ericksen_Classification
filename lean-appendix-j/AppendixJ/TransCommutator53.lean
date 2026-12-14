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

theorem read_q53 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (defect (metric s u) 0 1 (tx 1)) = q53 m p a z := by
  have f := Normal.forcing d.spec a
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    radial_second a z (along f 0) (grade_last _ 1 1),
    radial_second a z (along f 1) (grade_last _ 0 1),shift_eq d.spec,shift_eq d.spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,quad_mul,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,base_b,var_b,quad_b,last_base f,polar,
    read_n1_1 d a,read_n0_1 d a,read_e0_1 d a,read_e1_1 d a,read_e2_1 d a,
    n0_1,n1_1,e0_1,e1_1,e2_1,Pi.add_apply]
  try simp only [show (X (16 : Fin 17) : P) = tx 1 by rfl, dir_b, dir_t, read_n0_1 d a, n0_1]
  try simp only [Pi.add_apply, read_w0_0 d a, read_w0_2 d a, read_w0_3 d a, read_w0_4 d a, read_w0_5 d a, read_w0_6 d
    a, read_w0_7 d a, read_w0_8 d a, read_w0_10 d a, read_w0_11 d a, read_w0_13 d a, read_w0_14 d a,
    read_w0_16 d a, w0_0, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w0_8, w0_10, w0_11, w0_13, w0_14,
    w0_16]
  try simp only [show (X (16 : Fin 17) : P) = tx 1 by rfl, dir_b, dir_t, read_n1_1 d a, n1_1]
  try simp only [Pi.add_apply, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d a, read_w1_6 d
    a, read_w1_7 d a, read_w1_8 d a, read_w1_10 d a, read_w1_11 d a, read_w1_12 d a, read_w1_13 d a,
    read_w1_16 d a, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7, w1_8, w1_10, w1_11, w1_12, w1_13,
    w1_16]
  simp [rate,base_b,var_b,quad_b,cylinderPoint,cylinderPolynomials]
  unfold q53
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*p*a^3*((m + 1)⁻¹)*z 3*z 8 + 8*p*a^3*z 3*z 8 + 8*p*a^2*((m + 1)⁻¹)*z 6*z 8 + 8*p*a^2*((m + 1)⁻¹)*z 8*z
    10 + 8*p*a^2*z 6*z 8 + 8*p*a^2*z 8*z 10 + 8*a^3*((m + 1)⁻¹)*z 3*z 8 + 8*a^3*z 3*z 8 - 8*a^2*(p⁻¹)*z
    3*z 5 + 8*a^2*((m + 1)⁻¹)*z 3*z 5 + 8*a^2*((m + 1)⁻¹)*z 6*z 8 + 8*a^2*((m + 1)⁻¹)*z 8*z 10 -
    16*a^2*z 3*z 5 + 8*a^2*z 6*z 8 + 8*a^2*z 8*z 10 - 8*a*(p⁻¹)*((m + 1)⁻¹)*z 3*z 8 - 8*a*(p⁻¹)*z 5*z 6
    - 8*a*(p⁻¹)*z 5*z 10 - 8*a*((m + 1)⁻¹)*z 3*z 8 + 8*a*((m + 1)⁻¹)*z 5*z 6 + 8*a*((m + 1)⁻¹)*z 5*z 10
    + 2*a*((m + 1)⁻¹)*z 5*z 16 - 16*a*z 5*z 6 - 16*a*z 5*z 10 - 8*(p⁻¹)*((m + 1)⁻¹)*z 6*z 8 -
    8*(p⁻¹)*((m + 1)⁻¹)*z 8*z 10 - 8*((m + 1)⁻¹)*z 6*z 8 - 8*((m + 1)⁻¹)*z 8*z 10) * unit0 +
    (4*m*a^2*z 4*z 8 - 4*m*a*z 4*z 5 + 4*m*a*z 7*z 8 + 4*m*a*z 8*z 11 - 4*m*z 5*z 7 - 4*m*z 5*z 11 +
    4*a^2*((m + 1)⁻¹)*z 3*z 5 + 2*a^2*z 6*z 8 - 4*a*((m + 1)⁻¹)*z 4*z 5 + 4*a*((m + 1)⁻¹)*z 5*z 6 +
    4*a*((m + 1)⁻¹)*z 5*z 10 + 4*a*z 4*z 5 - 2*a*z 5*z 6 - 4*((m + 1)⁻¹)*z 5*z 7 - 4*((m + 1)⁻¹)*z 5*z
    11 + 4*z 5*z 7 + 4*z 5*z 11) * unit1 +
    (-8*p*a^3*(m⁻¹)*z 3*z 8 + 8*p*a^3*z 4*z 5 - 8*p*a^2*(m⁻¹)*z 6*z 8 - 8*p*a^2*(m⁻¹)*z 8*z 10 + 8*p*a^2*z
    5*z 7 + 8*p*a^2*z 5*z 11 - 8*a^3*(m⁻¹)*z 3*z 8 + 8*a^3*z 4*z 5 - 8*a^2*(m⁻¹)*z 3*z 5 - 8*a^2*(m⁻¹)*z
    6*z 8 - 8*a^2*(m⁻¹)*z 8*z 10 + 8*a^2*z 5*z 7 + 8*a^2*z 5*z 11 + 8*a*(m⁻¹)*(p⁻¹)*z 3*z 8 +
    8*a*(m⁻¹)*z 3*z 8 - 8*a*(m⁻¹)*z 5*z 6 - 8*a*(m⁻¹)*z 5*z 10 - 2*a*(m⁻¹)*z 5*z 16 - 8*a*(p⁻¹)*z 4*z 5
    - 8*a*z 4*z 5 + 8*(m⁻¹)*(p⁻¹)*z 6*z 8 + 8*(m⁻¹)*(p⁻¹)*z 8*z 10 + 8*(m⁻¹)*z 6*z 8 + 8*(m⁻¹)*z 8*z 10
    - 8*(p⁻¹)*z 5*z 7 - 8*(p⁻¹)*z 5*z 11 - 8*z 5*z 7 - 8*z 5*z 11) * unit2

end
end Ericksen.AppendixJ.Transverse
