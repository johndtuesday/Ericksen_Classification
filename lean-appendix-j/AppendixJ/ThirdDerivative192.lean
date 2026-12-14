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

theorem get_c192 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (condition s u 37)) = c192 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [radial_third a (family a x t b) (along f 2) Polar.grade37,shift_eq d.spec,move2 d]
  rw [Pencil.read_v44 d]
  unfold Pencil.v44
  simp only [odd,plus,minus,get_c44 d,c44]
  simp only [polar,read_q44 d a,q44,Pi.add_apply]
  try simp only [Pi.add_apply, get_second2_0 d, get_second2_1 d, get_second2_2 d, get_second2_3 d, get_second2_4 d,
    get_second2_5 d, get_second2_6 d, get_second2_7 d, get_second2_8 d, get_second2_9 d,
    get_second2_10 d, get_second2_11 d, get_second2_12 d, get_second2_13 d, get_second2_14 d,
    get_second2_15 d, get_second2_16 d, get_third2_5 d, get_third2_8 d, get_third2_13 d, second2_0,
    second2_1, second2_2, second2_3, second2_4, second2_5, second2_6, second2_7, second2_8,
    second2_9, second2_10, second2_11, second2_12, second2_13, second2_14, second2_15, second2_16,
    third2_5, third2_8, third2_13]
  try simp [family,rate]
  unfold c192
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (2*p^2*a^2*((m + 1)⁻¹)*x^2*t + 2*p*a^2*((m + 1)⁻¹)*x^2*t - 2*p*((m + 1)⁻¹)*x^2*t - 2*((m +
    1)⁻¹)*x^2*t) * unit0 +
    (1/2*a*((m + 1)⁻¹)^2*x^3 - 3/2*a*((m + 1)⁻¹)*x^3 + 2*(m⁻¹)*((m + 1)⁻¹)*x^2*t - 2*(m⁻¹)*x^2*t
    + 4*((m + 1)⁻¹)*x^2*t - 2*x^2*t) * unit1 +
    (-2*p^2*a^2*(m⁻¹)*x^2*t - 2*p*a^2*(m⁻¹)*x^2*t + 2*p*(m⁻¹)*x^2*t + 2*(m⁻¹)*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
