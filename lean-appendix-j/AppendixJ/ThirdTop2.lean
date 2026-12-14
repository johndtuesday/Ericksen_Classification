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

def cTop0_26 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  7/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 7/4*((m + 1)⁻¹)*x^2*t - 7/4*x^2*t

theorem get_cTop0_26 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 26) = cTop0_26 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 26]
  simp only [odd,plus,minus,get_cF26 d,cF26]
  simp only [polar,read_f26 d a,read_lift26 d a,lift26,f26,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_1 d, get_second0_2 d, get_second0_4 d, get_second0_5 d, get_second0_6 d,
    get_second0_7 d, get_second0_8 d, get_second0_11 d, get_second0_12 d, get_second0_13 d,
    get_second0_14 d, get_third0_12 d, second0_1, second0_2, second0_4, second0_5, second0_6,
    second0_7, second0_8, second0_11, second0_12, second0_13, second0_14, third0_12]
  try simp [family,rate]
  unfold cTop0_26
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  linear_combination
    (7/4*((m + 1)⁻¹)*x^2*t - 7/4*x^2*t) * unit1

def cTop1_17 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^3 + 1/4*p*a*x^3 - 1/4*a*((m + 1)⁻¹)*x^3 + 1/4*a*x^3 - 4*a*x*t^2 -
    (p⁻¹)*x^2*t - x^2*t

theorem get_cTop1_17 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 17) = cTop1_17 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move1 d,f _ 17]
  simp only [odd,plus,minus,get_cF17 d,cF17]
  simp only [polar,read_f17 d a,read_lift17 d a,lift17,f17,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_2 d, get_second1_3 d, get_second1_4 d, get_second1_5 d,
    get_second1_6 d, get_second1_8 d, get_second1_10 d, get_second1_12 d, get_second1_13 d,
    get_second1_14 d, get_third1_12 d, second1_0, second1_2, second1_3, second1_4, second1_5,
    second1_6, second1_8, second1_10, second1_12, second1_13, second1_14, third1_12]
  try simp [family,rate]
  unfold cTop1_17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cTop0_6 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*p*m*a*x*t^2 - 4*m*((p + 1)⁻¹)*t^3 + 4*m*t^3 - 32*m*t*b^2 - 24*a^2*t*b^2 - 4*a*x*t^2 - 35*((m + 1)⁻¹)*x^2*t + 35*x^2*t

theorem get_cTop0_6 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 6) = cTop0_6 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 6]
  simp only [odd,plus,minus,get_cF6 d,cF6]
  simp only [polar,read_f6 d a,read_lift6 d a,lift6,f6,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d,
    get_second0_10 d, get_second0_11 d, get_second0_13 d, get_third0_3 d, get_third0_4 d,
    get_third0_6 d, get_third0_7 d, get_third0_10 d, get_third0_11 d, second0_0, second0_1,
    second0_2, second0_3, second0_4, second0_5, second0_6, second0_7, second0_8, second0_9,
    second0_10, second0_11, second0_13, third0_3, third0_4, third0_6, third0_7, third0_10,
    third0_11]
  try simp [family,rate]
  unfold cTop0_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*a^2*t*b^2) * unit0 +
    (35*x^2*t) * unit2

def cTop0_2 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*p*m*a*x*t^2 - 2*p*a*x*t^2 - 4*m*((p + 1)⁻¹)*t^3 + 4*m*t^3 - 32*m*t*b^2 -
    28*a^2*(m⁻¹)*t*b^2 - 28*a^2*t*b^2 - 8*a*(m⁻¹)*x*t^2 - 8*a*x*t^2 - 1/2*(m⁻¹)*(p⁻¹)*x^2*t - 4*((p + 1)⁻¹)*t^3 + 71/2*x^2*t + 4*t^3 - 32*t*b^2

theorem get_cTop0_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 2) = cTop0_2 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 2]
  simp only [odd,plus,minus,get_cF2 d,cF2]
  simp only [polar,read_f2 d a,read_lift2 d a,lift2,f2,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_3 d, get_second0_4 d, get_second0_5 d,
    get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d, get_second0_10 d,
    get_second0_11 d, get_second0_13 d, get_third0_3 d, get_third0_4 d, get_third0_6 d,
    get_third0_7 d, get_third0_10 d, get_third0_11 d, second0_0, second0_1, second0_3, second0_4,
    second0_5, second0_6, second0_7, second0_8, second0_9, second0_10, second0_11, second0_13,
    third0_3, third0_4, third0_6, third0_7, third0_10, third0_11]
  try simp [family,rate]
  unfold cTop0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (8*a^2*t*b^2 + 1/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 1/2*((m + 1)⁻¹)*x^2*t) * unit0 +
    (-1/2*(m⁻¹)*((m + 1)⁻¹)*x^2*t + 1/2*(m⁻¹)*x^2*t - 1/2*((m + 1)⁻¹)*x^2*t + 1/2*x^2*t) * unit1 +
    (-1/2*(m⁻¹)*(p⁻¹)*x^2*t - 1/2*(m⁻¹)*x^2*t + 35*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
