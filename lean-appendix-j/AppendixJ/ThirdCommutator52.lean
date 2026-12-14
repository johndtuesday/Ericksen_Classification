import AppendixJ.ThirdConditions
import AppendixJ.ThirdTerminal
import AppendixJ.ThirdMotion0
import AppendixJ.ThirdMotion1
import AppendixJ.ThirdMotion2
import AppendixJ.TransConditions1
import AppendixJ.TransConditions2
import AppendixJ.PolarMotion

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem get_c52 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (defect (metric s u) 0 1 (tx 0)) = c52 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    radial_third a (family a x t b) (along f 0) (grade_last _ 1 0),
    radial_third a (family a x t b) (along f 1) (grade_last _ 0 0),shift_eq d.spec,shift_eq d.spec,
    move0 d,move1 d]
  simp only [Fin.sum_univ_three,dir_t,map_add,cube_mul,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,base_b,var_b,quad_b,cube_b,polar,
    odd,plus,minus,get_cN0_0 d,get_cN1_0 d,get_cN2_0 d,cN0_0,cN1_0,cN2_0,
    read_n1_0 d a,read_n0_0 d a,get_qN2_0 d,qN2_0,read_e0_0 d a,read_e1_0 d a,
    read_e2_0 d a,n0_0,n1_0,e0_0,e1_0,e2_0,Pi.add_apply]
  try simp only [get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d, get_second0_5
    d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d, get_second0_10 d,
    get_second0_11 d, get_second0_12 d, get_second0_13 d, get_second0_14 d, get_second0_15 d,
    get_second0_16 d, get_third0_3 d, get_third0_4 d, get_third0_7 d, get_third0_10 d,
    get_third0_11 d, get_third0_12 d, get_third0_14 d, get_third0_15 d, get_third0_16 d, second0_0,
    second0_1, second0_2, second0_3, second0_4, second0_5, second0_6, second0_7, second0_8,
    second0_9, second0_10, second0_11, second0_12, second0_13, second0_14, second0_15, second0_16,
    third0_3, third0_4, third0_7, third0_10, third0_11, third0_12, third0_14, third0_15, third0_16]
  try simp only [get_second1_0 d, get_second1_1 d, get_second1_2 d, get_second1_3 d, get_second1_4 d, get_second1_5
    d, get_second1_6 d, get_second1_7 d, get_second1_8 d, get_second1_9 d, get_second1_10 d,
    get_second1_11 d, get_second1_13 d, get_second1_14 d, get_second1_15 d, get_third1_3 d,
    get_third1_4 d, get_third1_10 d, get_third1_11 d, get_third1_15 d, second1_0, second1_1,
    second1_2, second1_3, second1_4, second1_5, second1_6, second1_7, second1_8, second1_9,
    second1_10, second1_11, second1_13, second1_14, second1_15, third1_3, third1_4, third1_10,
    third1_11, third1_15]
  try simp [family,rate,cylinderPoint,cylinderPolynomials]
  simp [base_b,var_b,cube_b,quad_b,cylinderPoint,cylinderPolynomials]
  unfold c52
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-8*p*a^2*((m + 1)⁻¹)*x^2*t - 2*p*a*((m + 1)⁻¹)^2*x^3 + 2*p*a*((m + 1)⁻¹)*x^3 - 8*a^2*((m +
    1)⁻¹)*x^2*t - 12*a^2*t*b^2 - 2*a*(p⁻¹)*((m + 1)⁻¹)^2*x^3 - 4*a*((m + 1)⁻¹)^2*x^3 +
    2*a*((m + 1)⁻¹)*x^3) * unit0 +
    (-3/2*((m + 1)⁻¹)*x^2*t + 3/2*x^2*t) * unit1 +
    (8*p*a^2*(m⁻¹)*x^2*t + 2*p*a*(m⁻¹)*((m + 1)⁻¹)*x^3 - 2*p*a*(m⁻¹)*x^3 + 8*a^2*(m⁻¹)*x^2*t +
    2*a*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*x^3 + 4*a*(m⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*(m⁻¹)*x^3 - 8*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
