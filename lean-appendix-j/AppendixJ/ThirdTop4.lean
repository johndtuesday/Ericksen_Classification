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

def cTop0_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -3/2*p*a*((m + 1)⁻¹)*x^2*t + 3/2*p*a*x^2*t - 4*a^3*(m⁻¹)*t*b^2 + 29/4*a*((m + 1)⁻¹)*x^2*t - a*((p + 1)⁻¹)*t^3 + a*t^3 - 9*a*t*b^2 + 1/4*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/4*((m + 1)⁻¹)*x^3 - 3*x*t^2

theorem get_cTop0_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 9) = cTop0_9 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 9]
  simp only [odd,plus,minus,get_cF9 d,cF9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_3 d, get_second0_4 d, get_second0_5 d,
    get_second0_6 d, get_second0_8 d, get_second0_9 d, get_second0_10 d, get_second0_11 d,
    get_second0_12 d, get_second0_13 d, get_second0_14 d, get_third0_3 d, get_third0_4 d,
    get_third0_10 d, get_third0_11 d, get_third0_12 d, get_third0_14 d, second0_0, second0_1,
    second0_3, second0_4, second0_5, second0_6, second0_8, second0_9, second0_10, second0_11,
    second0_12, second0_13, second0_14, third0_3, third0_4, third0_10, third0_11, third0_12,
    third0_14]
  try simp [family,rate]
  unfold cTop0_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cTop1_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^3 + 1/4*p*a*x^3 + 8*m*t*b^2 + 19*a^2*t*b^2 - 1/4*a*((m + 1)⁻¹)*x^3
    + 1/4*a*x^3 - 7*a*x*t^2 - 3/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 9/4*((m + 1)⁻¹)*x^2*t - 5*((p
    + 1)⁻¹)*t^3 - 9/4*x^2*t

theorem get_cTop1_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 9) = cTop1_9 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move1 d,f _ 9]
  simp only [odd,plus,minus,get_cF9 d,cF9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_1 d, get_second1_3 d, get_second1_4 d, get_second1_5 d,
    get_second1_6 d, get_second1_8 d, get_second1_9 d, get_second1_10 d, get_second1_11 d,
    get_second1_12 d, get_second1_13 d, get_second1_14 d, get_third1_3 d, get_third1_4 d,
    get_third1_10 d, get_third1_11 d, get_third1_12 d, get_third1_14 d, second1_0, second1_1,
    second1_3, second1_4, second1_5, second1_6, second1_8, second1_9, second1_10, second1_11,
    second1_12, second1_13, second1_14, third1_3, third1_4, third1_10, third1_11, third1_12,
    third1_14]
  try simp [family,rate]
  unfold cTop1_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cTop0_16 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/2*p*((m + 1)⁻¹)*x^2*b + 1/2*p*x^2*b - 4*a^2*(m⁻¹)*t^2*b - (p⁻¹)*((m + 1)⁻¹)*x^2*b -
    3/2*((m + 1)⁻¹)*x^2*b + 1/2*x^2*b - 4*t^2*b

theorem get_cTop0_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 16) = cTop0_16 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 16]
  simp only [odd,plus,minus,get_cF16 d,cF16]
  simp only [polar,read_f16 d a,read_lift16 d a,lift16,f16,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_10 d,
    get_second0_11 d, get_second0_12 d, get_second0_13 d, get_second0_14 d, get_third0_5 d,
    get_third0_13 d, second0_0, second0_1, second0_2, second0_3, second0_4, second0_5, second0_6,
    second0_7, second0_8, second0_10, second0_11, second0_12, second0_13, second0_14, third0_5,
    third0_13]
  try simp [family,rate]
  unfold cTop0_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (a*(p⁻¹)*((m + 1)⁻¹)*x*t*b + a*((m + 1)⁻¹)*x*t*b) * unit0 +
    (-1/2*((m + 1)⁻¹)*x^2*b + 1/2*x^2*b) * unit1 +
    (-a*(m⁻¹)*(p⁻¹)*x*t*b - a*(m⁻¹)*x*t*b) * unit2

def cTop0_12 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/2*p^2*a^2*((m + 1)⁻¹)*x^2*b - 1/2*p^2*a^2*x^2*b - 4*p*a^2*(m⁻¹)*t^2*b + p*a^2*((m +
    1)⁻¹)*x^2*b - 1/2*p*a^2*x^2*b - 4*p*a^2*t^2*b - p*a*x*t*b - 1/2*p*((m + 1)⁻¹)*x^2*b + 1/2*p*x^2*b + 1/2*a^2*((m + 1)⁻¹)*x^2*b - 4*a^2*t^2*b - a*x*t*b -
    1/2*((m + 1)⁻¹)*x^2*b + 1/2*x^2*b + 4*t^2*b

theorem get_cTop0_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 12) = cTop0_12 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 12]
  simp only [odd,plus,minus,get_cF12 d,cF12]
  simp only [polar,read_f12 d a,read_lift12 d a,lift12,f12,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d,
    get_second0_10 d, get_second0_11 d, get_second0_12 d, get_second0_13 d, get_third0_5 d,
    get_third0_13 d, second0_0, second0_1, second0_2, second0_3, second0_4, second0_5, second0_6,
    second0_7, second0_8, second0_9, second0_10, second0_11, second0_12, second0_13, third0_5,
    third0_13]
  try simp [family,rate]
  unfold cTop0_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (p*a*((m + 1)⁻¹)*x*t*b + a*((m + 1)⁻¹)*x*t*b) * unit0 +
    (-p*a*(m⁻¹)*x*t*b - a*(m⁻¹)*x*t*b) * unit2

end
end Ericksen.AppendixJ.Third
