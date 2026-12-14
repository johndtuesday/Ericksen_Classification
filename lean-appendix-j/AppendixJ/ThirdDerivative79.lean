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

theorem get_c79 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (condition s u 0)) = c79 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [radial_third a (family a x t b) (along f 0) (grade_first _ _),shift_eq d.spec,move0 d]
  simp only [Normal.row7 d.spec f,profile,Pivot.first,delta,d.em,d.eh,d.ep,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [odd,plus,minus,get_c7 d,c7]
  simp only [polar,read_q7 d a,q7,Pi.add_apply]
  try simp only [Pi.add_apply, get_second0_0 d, get_second0_1 d, get_second0_2 d, get_second0_3 d, get_second0_4 d,
    get_second0_5 d, get_second0_6 d, get_second0_7 d, get_second0_8 d, get_second0_9 d,
    get_second0_10 d, get_second0_11 d, get_second0_12 d, get_second0_13 d, get_second0_14 d,
    get_second0_15 d, get_second0_16 d, get_third0_3 d, get_third0_4 d, get_third0_6 d,
    get_third0_7 d, get_third0_10 d, get_third0_11 d, get_third0_12 d, get_third0_14 d,
    get_third0_15 d, get_third0_16 d, second0_0, second0_1, second0_2, second0_3, second0_4,
    second0_5, second0_6, second0_7, second0_8, second0_9, second0_10, second0_11, second0_12,
    second0_13, second0_14, second0_15, second0_16, third0_3, third0_4, third0_6, third0_7,
    third0_10, third0_11, third0_12, third0_14, third0_15, third0_16]
  try simp [family,rate]
  unfold c79
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-8*p*a^2*x^2*t - 2*p*a*((m + 1)⁻¹)*x^3 + 2*p*a*x^3 - 8*a^2*x^2*t + 48*a^2*t*b^2 -
    2*a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 4*a*((m + 1)⁻¹)*x^3 + 2*a*x^3) * unit0 +
    (8*p*a^2*(m⁻¹)*x^2*t + 2*p*a*(m⁻¹)*((m + 1)⁻¹)*x^3 - 2*p*a*(m⁻¹)*x^3 + 8*a^2*(m⁻¹)*x^2*t +
    2*a*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*x^3 + 4*a*(m⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*(m⁻¹)*x^3 + 32*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
