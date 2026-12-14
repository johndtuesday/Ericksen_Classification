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

def c0_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*z 2*z 5 + p*a^2*z 3*z 8 + 1/2*p*a*(m⁻¹)*z 2*z 13 + p*a*(m⁻¹)*z 6*z 8 + 1/2*p*a*(m⁻¹)*z 6*z 13 +
    2*p*a*z 0*z 14 - p*a*z 2*z 8 + 2*p*a*z 6*z 8 + 1/2*p*a*z 6*z 13 + p*a*z 8*z 10 + a^2*z 2*z 5 +
    a*(m⁻¹)*z 2*z 13 + 2*a*(m⁻¹)*z 4*z 13 + a*(m⁻¹)*z 6*z 8 - a*z 2*z 8 + 1/2*a*z 2*z 13 - a*z 4*z 8 +
    2*a*z 4*z 13 + 3*a*z 5*z 12 + a*z 6*z 8 + 1/2*(m⁻¹)*z 1*z 16 + (m⁻¹)*z 3*z 13 + 1/2*(m⁻¹)*z 7*z 13 -
    (p⁻¹)*z 2*z 5 - 2*z 1*z 14 + 1/2*z 1*z 16 - z 2*z 5 + z 3*z 13 + z 5*z 14 - z 7*z 8 + 1/2*z 7*z 13 -
    z 8*z 11 + 2*z 8*z 12

theorem read_c0_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 3) = c0_3 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_12 d a, read_l1_12 d a, read_l2_12 d a, l0_12, l1_12, l2_12]
  try simp only [gradientLin]
  try rw [show quad a z (second (metric s u) bx qx tx 0 3) = g0_3 m p a z by
    simpa only [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q] using read_g0_3 d a z]
  try rw [show quad a z (second (metric s u) bx qx tx 1 3) = g1_3 m p a z by
    simpa only [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q] using read_g1_3 d a z]
  try simp only [g0_3, g1_3]
  unfold c0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def c0_5 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*(m⁻¹)*z 6*z 8 - p*a^2*z 2*z 8 + p*a^2*z 6*z 8 + a^2*(m⁻¹)*z 6*z 8 - a^2*z 2*z 8 + a^2*z 3*z 5 +
    a^2*z 6*z 8 + 3/2*a*(m⁻¹)*z 3*z 13 - a*(p⁻¹)*z 2*z 5 - a*(p⁻¹)*z 4*z 5 + 2*a*z 0*z 12 - a*z 2*z 5 +
    3/2*a*z 3*z 13 + a*z 5*z 6 + a*z 5*z 10 + 2*a*z 5*z 14 + a*z 8*z 12 + 1/2*(m⁻¹)*(p⁻¹)*z 4*z 13 +
    1/2*(m⁻¹)*z 0*z 16 - 1/2*(m⁻¹)*z 2*z 13 + 2*(m⁻¹)*z 6*z 13 - 2*(p⁻¹)*z 1*z 12 + (p⁻¹)*z 2*z 8 -
    1/2*(p⁻¹)*z 2*z 13 + 1/2*(p⁻¹)*z 4*z 13 - (p⁻¹)*z 5*z 7 - (p⁻¹)*z 5*z 11 + 1/2*z 0*z 16 + z 2*z 8 -
    z 2*z 13 + 2*z 6*z 13 + 3*z 8*z 14

theorem read_c0_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 5) = c0_5 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_14 d a, read_l1_14 d a, read_l2_14 d a, l0_14, l1_14, l2_14]
  try simp only [gradientLin]
  try rw [show quad a z (second (metric s u) bx qx tx 0 5) = g0_5 m p a z by
    simpa only [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q] using read_g0_5 d a z]
  try rw [show quad a z (second (metric s u) bx qx tx 1 5) = g1_5 m p a z by
    simpa only [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q] using read_g1_5 d a z]
  try simp only [g0_5, g1_5]
  unfold c0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def c0_2 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*z 7*z 8 - 1/2*a*(m⁻¹)*z 2*z 13 - 1/2*a*(m⁻¹)*z 4*z 13 - a*z 0*z 4 + 2*a*z 1*z 3 - a*z 1*z 7 +
    2*a*z 1*z 11 - a*z 3*z 5 + a*z 4*z 9 - 1/2*a*z 4*z 13 + a*z 5*z 11 + (p⁻¹)*z 2*z 5 + z 0*z 3 + 2*z
    0*z 11 + 3*z 1*z 6 + z 1*z 15 + z 2*z 5 + z 7*z 9 + z 8*z 11

theorem read_c0_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 2) = c0_2 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_11 d a, read_l1_11 d a, read_l2_11 d a, l0_11, l1_11, l2_11]
  try simp only [gradientLin]
  try rw [show quad a z (second (metric s u) bx qx tx 0 2) = g0_2 m p a z by
    simpa only [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q] using read_g0_2 d a z]
  try rw [show quad a z (second (metric s u) bx qx tx 1 2) = g1_2 m p a z by
    simpa only [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q] using read_g1_2 d a z]
  try simp only [g0_2, g1_2]
  unfold c0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def c0_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*(m⁻¹)*z 6*z 8 - p*a^2*z 2*z 8 + p*a^2*z 6*z 8 - 2*m*a*z 1*z 4 - 6*m*z 1*z 7 - 4*m*z 1*z 11 + 2*m*z
    4*z 9 + 2*m*z 5*z 7 + a^2*(m⁻¹)*z 6*z 8 - 3*a^2*z 0*z 4 - a^2*z 1*z 7 - a^2*z 2*z 8 + a^2*z 3*z 5 +
    a^2*z 6*z 8 + 3/2*a*(m⁻¹)*z 3*z 13 - a*z 0*z 3 - 2*a*z 0*z 7 + 4*a*z 0*z 11 + 2*a*z 0*z 12 - 3*a*z
    1*z 6 - 2*a*z 1*z 10 - a*z 1*z 14 - 3*a*z 3*z 8 + a*z 3*z 9 + 3/2*a*z 3*z 13 - a*z 5*z 6 + 2*a*z 5*z
    10 + a*z 5*z 14 - a*z 7*z 8 - a*z 8*z 11 + a*z 8*z 12 + 1/2*(m⁻¹)*z 0*z 16 + (p⁻¹)*z 3*z 5 - 2*z 0*z
    6 - 2*z 0*z 10 - z 0*z 14 + z 0*z 15 + 1/2*z 0*z 16 - 1/2*z 2*z 13 + z 6*z 8 - z 6*z 9 + z 8*z 10

theorem read_c0_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 1) = c0_1 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_10 d a, read_l1_10 d a, read_l2_10 d a, l0_10, l1_10, l2_10]
  try simp only [gradientLin]
  try rw [show quad a z (second (metric s u) bx qx tx 0 1) = g0_1 m p a z by
    simpa only [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q] using read_g0_1 d a z]
  try rw [show quad a z (second (metric s u) bx qx tx 1 1) = g1_1 m p a z by
    simpa only [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q] using read_g1_1 d a z]
  try simp only [g0_1, g1_1]
  unfold c0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def c1_3 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a^2*z 5^2 + 1/2*p*a*(m⁻¹)*z 5*z 13 + p*a*z 3*z 14 + 1/2*p*a*z 5*z 13 + a^2*z 5^2 + 1/2*a*(m⁻¹)*z 5*z
    13 + 1/2*a*z 5*z 13 + 1/2*(m⁻¹)*z 4*z 16 - (p⁻¹)*z 5^2 - z 4*z 14 + 1/2*z 4*z 16 - z 5^2

theorem read_c1_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 1 3) = c1_3 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_12 d a, read_l1_12 d a, read_l2_12 d a, l0_12, l1_12, l2_12]
  try simp only [gradientLin]
  unfold c1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
