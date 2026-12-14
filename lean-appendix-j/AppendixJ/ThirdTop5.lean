import AppendixJ.ThirdMotion0
import AppendixJ.ThirdMotion1
import AppendixJ.ThirdMotion2
import AppendixJ.ThirdSecond0
import AppendixJ.ThirdSecond1
import AppendixJ.ThirdSecond2
import AppendixJ.ThirdDirection0
import AppendixJ.ThirdDirection1
import AppendixJ.ThirdDirection2
import AppendixJ.TransLinear1
import AppendixJ.TransLinear2
import AppendixJ.TransLinear3

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def cTop2_14 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/2*p^2*a^2*((m + 1)⁻¹)*x^2*b - 1/2*p^2*a^2*x^2*b + p*a^2*((m + 1)⁻¹)*x^2*b - 1/2*p*a^2*x^2*b - 2*p*a^2*t^2*b + 3*p*a*x*t*b + 1/2*a^2*((m + 1)⁻¹)*x^2*b + 3*a*x*t*b

theorem get_cTop2_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 14) = cTop2_14 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move2 d,f _ 14]
  simp only [odd,plus,minus,get_cF14 d,cF14]
  simp only [polar,read_f14 d a,read_lift14 d a,lift14,f14,Pi.add_apply]
  try simp only [Pi.add_apply, get_second2_0 d, get_second2_2 d, get_second2_3 d, get_second2_4 d, get_second2_5 d,
    get_second2_6 d, get_second2_8 d, get_second2_10 d, get_second2_12 d, get_second2_13 d,
    get_second2_14 d, get_third2_14 d, second2_0, second2_2, second2_3, second2_4, second2_5,
    second2_6, second2_8, second2_10, second2_12, second2_13, second2_14, third2_14]
  try simp [family,rate]
  unfold cTop2_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (1/2*a^2*((m + 1)⁻¹)*x^2*b + 3*a*x*t*b) * unit1

def cTop0_25 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/2*a*((m + 1)⁻¹)*x^2*b - 6*(p⁻¹)*x*t*b - 6*x*t*b

theorem get_cTop0_25 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 25) = cTop0_25 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 25]
  simp only [odd,plus,minus,get_cF25 d,cF25]
  simp only [polar,read_f25 d a,read_lift25 d a,lift25,f25,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d,
    get_second0_10 d, get_second0_11 d, get_second0_13 d, get_second0_14 d, get_third0_8 d,
    get_third0_13 d, second0_0, second0_1, second0_2, second0_3, second0_4, second0_5, second0_6,
    second0_7, second0_8, second0_9, second0_10, second0_11, second0_13, second0_14, third0_8,
    third0_13]
  try simp [family,rate]
  unfold cTop0_25
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (a^2*(p⁻¹)*((m + 1)⁻¹)*x*t*b + a^2*((m + 1)⁻¹)*x*t*b) * unit0 +
    (-a^2*(m⁻¹)*(p⁻¹)*x*t*b - a^2*(m⁻¹)*x*t*b) * unit2

def cTop0_11 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  6*p*a^2*(m⁻¹)*x*t*b + 6*p*a^2*x*t*b + p*a*x^2*b + 6*a^2*(m⁻¹)*x*t*b + 6*a^2*x*t*b + 4*a*(m⁻¹)*t^2*b + a*x^2*b + 4*a*t^2*b

theorem get_cTop0_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 11) = cTop0_11 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 11]
  simp only [odd,plus,minus,get_cF11 d,cF11]
  simp only [polar,read_f11 d a,read_lift11 d a,lift11,f11,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_10 d, get_second0_11 d,
    get_second0_12 d, get_second0_13 d, get_second0_14 d, get_third0_8 d, get_third0_13 d,
    second0_0, second0_1, second0_2, second0_3, second0_4, second0_6, second0_7, second0_8,
    second0_10, second0_11, second0_12, second0_13, second0_14, third0_8, third0_13]
  try simp [family,rate]
  unfold cTop0_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cTop2_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  3*p*a^2*x*t*b + 1/2*p*a*((m + 1)⁻¹)*x^2*b - 1/2*p*a*x^2*b + 3*a^2*x*t*b -
    a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/2*a*((m + 1)⁻¹)*x^2*b - 1/2*a*x^2*b - 8*a*t^2*b -
    3*(p⁻¹)*x*t*b - 3*x*t*b

theorem get_cTop2_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 9) = cTop2_9 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move2 d,f _ 9]
  simp only [odd,plus,minus,get_cF9 d,cF9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [Pi.add_apply, get_second2_0 d, get_second2_1 d, get_second2_3 d, get_second2_4 d, get_second2_5 d,
    get_second2_6 d, get_second2_8 d, get_second2_9 d, get_second2_10 d, get_second2_11 d,
    get_second2_12 d, get_second2_13 d, get_second2_14 d, get_third2_3 d, get_third2_4 d,
    get_third2_10 d, get_third2_11 d, get_third2_12 d, get_third2_14 d, second2_0, second2_1,
    second2_3, second2_4, second2_5, second2_6, second2_8, second2_9, second2_10, second2_11,
    second2_12, second2_13, second2_14, third2_3, third2_4, third2_10, third2_11, third2_12,
    third2_14]
  try simp [family,rate]
  unfold cTop2_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
