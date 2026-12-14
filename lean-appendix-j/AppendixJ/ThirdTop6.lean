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

def cTop2_17 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  3*p*a^2*x*t*b + 1/2*p*a*((m + 1)⁻¹)*x^2*b - 1/2*p*a*x^2*b + 3*a^2*x*t*b +
    1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^2*b + a*((m + 1)⁻¹)*x^2*b - 1/2*a*x^2*b

theorem get_cTop2_17 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 17) = cTop2_17 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [as_derivative,radial_third a (family a x t b) (along f _) (grade_r _ _),shift_eq d.spec,move2 d,f _ 17]
  simp only [odd,plus,minus,get_cF17 d,cF17]
  simp only [polar,read_f17 d a,read_lift17 d a,lift17,f17,Pi.add_apply]
  try simp only [Pi.add_apply, get_second2_0 d, get_second2_2 d, get_second2_3 d, get_second2_4 d, get_second2_5 d,
    get_second2_6 d, get_second2_8 d, get_second2_10 d, get_second2_12 d, get_second2_13 d,
    get_second2_14 d, get_third2_12 d, second2_0, second2_2, second2_3, second2_4, second2_5,
    second2_6, second2_8, second2_10, second2_12, second2_13, second2_14, third2_12]
  try simp [family,rate]
  unfold cTop2_17
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
