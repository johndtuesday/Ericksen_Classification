import AppendixJ.ThirdForce1
import AppendixJ.ThirdForce2
import AppendixJ.ThirdForce3
import AppendixJ.ThirdForce4
import AppendixJ.ThirdForce5
import AppendixJ.ThirdForms
import AppendixJ.ThirdSecond2
import AppendixJ.ThirdMotion2
import AppendixJ.BalanceBridge

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def seed32 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -4*a*t^2*b

theorem get_seed32 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (seedA s u) = seed32 m p a x t b := by
  simp only [map_add, map_smul, smul_eq_mul, seedA, get_cF15 d, get_cF5 d, cF15, cF5, d.eh]
  unfold seed32
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*a*((m + 1)⁻¹)*t^2*b) * unit0 +
    (-4*a*t^2*b) * unit2

theorem get_c32 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (condition s u 25) = c32 m p a x t b := by
  rw [stage32]
  have f := Normal.forcing d.spec a
  rw [radial_third a (family a x t b) (along f 2) gradeA,shift_eq d.spec,move2 d]
  have start := lowerA d.spec a
  simp only [odd,plus,minus,get_seed32 d,seed32]
  simp only [start.flat, polar, start.value, d.em, d.eh, qa]
  try simp only [Pi.add_apply, get_second2_2 d, get_second2_3 d, get_second2_4 d, get_second2_5 d, get_second2_6 d,
    get_second2_10 d, get_second2_11 d, get_second2_12 d, get_second2_13 d, second2_2, second2_3,
    second2_4, second2_5, second2_6, second2_10, second2_11, second2_12, second2_13]
  try simp [family,rate]
  unfold c32
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*p*a*x^2*t + p*((m + 1)⁻¹)*x^3 - p*x^3 + 4*a*x^2*t + (p⁻¹)*((m + 1)⁻¹)*x^3 + 2*((m +
    1)⁻¹)*x^3 - x^3) * unit2

end
end Ericksen.AppendixJ.Third
