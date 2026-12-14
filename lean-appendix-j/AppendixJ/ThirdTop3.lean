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

def cTop0_4 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  20*a^2*(m⁻¹)*t*b^2 + 8*a*(m⁻¹)*x*t^2 + 1/2*(m⁻¹)*(p⁻¹)*x^2*t - 1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 33/2*((m + 1)⁻¹)*x^2*t + 16*t*b^2

theorem get_cTop0_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 4) = cTop0_4 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 4]
  simp only [odd,plus,minus,get_cF4 d,cF4]
  simp only [polar,read_f4 d a,read_lift4 d a,lift4,f4,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d,
    get_second0_10 d, get_second0_11 d, get_second0_13 d, get_third0_3 d, get_third0_4 d,
    get_third0_6 d, get_third0_7 d, get_third0_10 d, get_third0_11 d, second0_0, second0_1,
    second0_2, second0_3, second0_4, second0_5, second0_6, second0_7, second0_8, second0_9,
    second0_10, second0_11, second0_13, third0_3, third0_4, third0_6, third0_7, third0_10,
    third0_11]
  try simp [family,rate]
  unfold cTop0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 1/2*((m + 1)⁻¹)*x^2*t) * unit0 +
    (1/2*(m⁻¹)*((m + 1)⁻¹)*x^2*t - 1/2*(m⁻¹)*x^2*t) * unit1 +
    (1/2*(m⁻¹)*(p⁻¹)*x^2*t + 1/2*(m⁻¹)*x^2*t) * unit2

def cTop1_6 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/2*p*m*a*x^2*t + 1/2*p*a*((m + 1)⁻¹)*x^2*t - 1/2*p*a*x^2*t + 44*m*a*t*b^2 - 8*m*x*t^2 + 32*a^3*t*b^2 + 1/2*a*((m + 1)⁻¹)*x^2*t - 1/2*a*x^2*t

theorem get_cTop1_6 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 6) = cTop1_6 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move1 d,f _ 6]
  simp only [odd,plus,minus,get_cF6 d,cF6]
  simp only [polar,read_f6 d a,read_lift6 d a,lift6,f6,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_1 d, get_second1_2 d, get_second1_3 d, get_second1_4 d,
    get_second1_5 d, get_second1_6 d, get_second1_7 d, get_second1_8 d, get_second1_9 d,
    get_second1_10 d, get_second1_11 d, get_second1_13 d, get_third1_3 d, get_third1_4 d,
    get_third1_6 d, get_third1_7 d, get_third1_10 d, get_third1_11 d, second1_0, second1_1,
    second1_2, second1_3, second1_4, second1_5, second1_6, second1_7, second1_8, second1_9,
    second1_10, second1_11, second1_13, third1_3, third1_4, third1_6, third1_7, third1_10,
    third1_11]
  try simp [family,rate]
  unfold cTop1_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/2*m*a*((m + 1)⁻¹)*x^2*t) * unit1 +
    (-1/2*p*a*x^2*t - 1/2*a*x^2*t) * unit2

def cTop1_2 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/2*p*m*a*x^2*t + 68*m*a*t*b^2 - 8*m*x*t^2 + 64*a^3*(m⁻¹)*t*b^2 + 64*a^3*t*b^2 -
    4*a*(m⁻¹)*((p + 1)⁻¹)*t^3 - 4*a*((p + 1)⁻¹)*t^3 - 7/2*a*x^2*t + 68*a*t*b^2 -
    2*(m⁻¹)*(p⁻¹)*x*t^2 - 2*(p⁻¹)*x*t^2 - 8*x*t^2

theorem get_cTop1_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 2) = cTop1_2 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move1 d,f _ 2]
  simp only [odd,plus,minus,get_cF2 d,cF2]
  simp only [polar,read_f2 d a,read_lift2 d a,lift2,f2,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_1 d, get_second1_3 d, get_second1_4 d, get_second1_5 d,
    get_second1_6 d, get_second1_7 d, get_second1_8 d, get_second1_9 d, get_second1_10 d,
    get_second1_11 d, get_second1_13 d, get_third1_3 d, get_third1_4 d, get_third1_6 d,
    get_third1_7 d, get_third1_10 d, get_third1_11 d, second1_0, second1_1, second1_3, second1_4,
    second1_5, second1_6, second1_7, second1_8, second1_9, second1_10, second1_11, second1_13,
    third1_3, third1_4, third1_6, third1_7, third1_10, third1_11]
  try simp [family,rate]
  unfold cTop1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-3*a*((m + 1)⁻¹)*x^2*t + 24*a*t*b^2) * unit0 +
    (-1/2*m*a*((m + 1)⁻¹)*x^2*t - 1/2*a*((m + 1)⁻¹)*x^2*t) * unit1 +
    (-1/2*p*a*x^2*t + 3*a*(m⁻¹)*x^2*t - 1/2*a*x^2*t) * unit2

def cTop1_4 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -64*a^3*(m⁻¹)*t*b^2 + 4*a*(m⁻¹)*((p + 1)⁻¹)*t^3 + 3*a*((m + 1)⁻¹)*x^2*t - 56*a*t*b^2 +
    2*(m⁻¹)*(p⁻¹)*x*t^2 + 4*x*t^2

theorem get_cTop1_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 4) = cTop1_4 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move1 d,f _ 4]
  simp only [odd,plus,minus,get_cF4 d,cF4]
  simp only [polar,read_f4 d a,read_lift4 d a,lift4,f4,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_1 d, get_second1_2 d, get_second1_3 d, get_second1_4 d,
    get_second1_5 d, get_second1_6 d, get_second1_7 d, get_second1_8 d, get_second1_9 d,
    get_second1_10 d, get_second1_11 d, get_second1_13 d, get_third1_3 d, get_third1_4 d,
    get_third1_6 d, get_third1_7 d, get_third1_10 d, get_third1_11 d, second1_0, second1_1,
    second1_2, second1_3, second1_4, second1_5, second1_6, second1_7, second1_8, second1_9,
    second1_10, second1_11, second1_13, third1_3, third1_4, third1_6, third1_7, third1_10,
    third1_11]
  try simp [family,rate]
  unfold cTop1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (3*a*((m + 1)⁻¹)*x^2*t - 24*a*t*b^2) * unit0 +
    (-3*a*(m⁻¹)*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
