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

theorem get_c113 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (condition s u 11)) = c113 m p a x t b := by
  have f := Normal.forcing d.spec a
  rw [radial_third a (family a x t b) (along f 1) Polar.grade11,shift_eq d.spec,move1 d]
  simp only [Normal.row18 d.spec f,profile,Pivot.first,delta,d.em,d.eh,d.ep,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [odd,plus,minus,get_c18 d,c18]
  simp only [polar,read_q18 d a,q18,Pi.add_apply]
  try simp only [Pi.add_apply, get_second1_0 d, get_second1_1 d, get_second1_2 d, get_second1_3 d, get_second1_4 d,
    get_second1_5 d, get_second1_6 d, get_second1_7 d, get_second1_8 d, get_second1_9 d,
    get_second1_10 d, get_second1_11 d, get_second1_13 d, get_second1_14 d, get_second1_15 d,
    get_third1_3 d, get_third1_4 d, get_third1_6 d, get_third1_7 d, get_third1_10 d, get_third1_11
    d, get_third1_14 d, get_third1_15 d, second1_0, second1_1, second1_2, second1_3, second1_4,
    second1_5, second1_6, second1_7, second1_8, second1_9, second1_10, second1_11, second1_13,
    second1_14, second1_15, third1_3, third1_4, third1_6, third1_7, third1_10, third1_11,
    third1_14, third1_15]
  try simp [family,rate]
  unfold c113
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-2*a*(p⁻¹)*x^3 - 2*a*x^3 + 8*(p⁻¹)*x^2*t + 40*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
