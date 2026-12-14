import AppendixJ.ThirdMotion0
import AppendixJ.ThirdMotion1
import AppendixJ.ThirdMotion2
import AppendixJ.ThirdSecond0
import AppendixJ.ThirdSecond1
import AppendixJ.ThirdSecond2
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

def qTop0_25 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/4*a*((m + 1)⁻¹)*x^2 - 2*a*t^2 + 2*(p⁻¹)*x*t + 2*x*t

theorem get_qTop0_25 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 25) = qTop0_25 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 25]
  simp only [polar,read_f25 d a,read_lift25 d a,lift25,f25,Pi.add_apply]
  try simp only [get_second0_8 d, get_second0_13 d, second0_8, second0_13]
  try simp [family,rate]
  unfold qTop0_25
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def qTop0_11 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -2*p*a^2*(m⁻¹)*x*t - 2*p*a^2*x*t - 1/2*p*a*x^2 - 2*a^2*(m⁻¹)*x*t - 2*a^2*x*t +
    4*a*(m⁻¹)*t^2 - 1/2*a*x^2 + 4*a*t^2

theorem get_qTop0_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 11) = qTop0_11 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move0 d,f _ 11]
  simp only [polar,read_f11 d a,read_lift11 d a,lift11,f11,Pi.add_apply]
  try simp only [get_second0_8 d, get_second0_13 d, second0_8, second0_13]
  try simp [family,rate]
  unfold qTop0_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def qTop2_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -p*a^2*x*t - 1/4*p*a*((m + 1)⁻¹)*x^2 + 1/4*p*a*x^2 - a^2*x*t + 1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^2
    + 1/4*a*((m + 1)⁻¹)*x^2 + 1/4*a*x^2 - 9*a*t^2 + (p⁻¹)*x*t + x*t

theorem get_qTop2_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 9) = qTop2_9 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move2 d,f _ 9]
  simp only [polar,read_f9 d a,read_lift9 d a,lift9,f9,Pi.add_apply]
  try simp only [get_second2_3 d, get_second2_4 d, get_second2_10 d, get_second2_11 d, get_second2_12 d,
    get_second2_14 d, second2_3, second2_4, second2_10, second2_11, second2_12, second2_14]
  try simp [family,rate]
  unfold qTop2_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def qTop2_17 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -p*a^2*x*t - 1/4*p*a*((m + 1)⁻¹)*x^2 + 1/4*p*a*x^2 - a^2*x*t - 1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2
    - 1/2*a*((m + 1)⁻¹)*x^2 + 1/4*a*x^2

theorem get_qTop2_17 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 17) = qTop2_17 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_second a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move2 d,f _ 17]
  simp only [polar,read_f17 d a,read_lift17 d a,lift17,f17,Pi.add_apply]
  try simp only [get_second2_12 d, second2_12]
  try simp [family,rate]
  unfold qTop2_17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
