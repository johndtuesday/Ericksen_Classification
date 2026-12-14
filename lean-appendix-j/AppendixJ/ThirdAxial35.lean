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

def seed35 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  4*m*t^2*b + 4*t^2*b

theorem get_seed35 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (Balance.seed s u) = seed35 m p a x t b := by
  have r : Pivot.scale s u-1 = m⁻¹ := by rw [d.eh]; field_simp [d.hm]
  simp only [Balance.seed,r]
  simp only [map_add, map_smul, smul_eq_mul, Balance.seed, get_cF20 d, get_cF16 d, cF20, cF16, r, d.eh]
  unfold seed35
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-1/2*m*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/2*m*((m + 1)⁻¹)*x^2*b - 4*m*t^2*b - 1/2*(p⁻¹)*((m +
    1)⁻¹)*x^2*b - 1/2*((m + 1)⁻¹)*x^2*b - 4*t^2*b) * unit0 +
    (-1/2*(p⁻¹)*x^2*b - 1/2*x^2*b) * unit2

theorem get_c35 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (condition s u 28) = c35 m p a x t b := by
  rw [Balance.axial_seed]
  have f := Normal.forcing d.spec a
  rw [radial_third a (family a x t b) (along f 2) (Balance.grade_seed _ _),shift_eq d.spec,move2 d]
  have start := Balance.lower d.spec a
  simp only [odd,plus,minus,get_seed35 d,seed35]
  simp only [start.flat, polar, start.value, d.em, d.eh, Balance.scaledB, qb]
  try simp only [Pi.add_apply, get_second2_2 d, get_second2_4 d, get_second2_6 d, get_second2_7 d, get_second2_8 d,
    get_second2_10 d, get_second2_11 d, get_second2_13 d, get_second2_14 d, second2_2, second2_4,
    second2_6, second2_7, second2_8, second2_10, second2_11, second2_13, second2_14]
  try simp [family,rate]
  unfold c35
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-p*m*a*((m + 1)⁻¹)^2*x^3 + p*m*a*((m + 1)⁻¹)*x^3 - p*a*((m + 1)⁻¹)^2*x^3 + p*a*((m + 1)⁻¹)*x^3 -
    m*a*(p⁻¹)*((m + 1)⁻¹)^2*x^3 - 2*m*a*((m + 1)⁻¹)^2*x^3 + m*a*((m + 1)⁻¹)*x^3 - 4*m*(p⁻¹)*((m +
    1)⁻¹)*x^2*t - 4*m*((m + 1)⁻¹)*x^2*t - 4*m*t^3 - a*(p⁻¹)*((m + 1)⁻¹)^2*x^3 - 2*a*((m +
    1)⁻¹)^2*x^3 + a*((m + 1)⁻¹)*x^3 - 4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 4*((m + 1)⁻¹)*x^2*t - 4*t^3) * unit0 +
    (-p*a*((m + 1)⁻¹)*x^3 + p*a*x^3 - a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*((m + 1)⁻¹)*x^3 + a*x^3 -
    4*(p⁻¹)*x^2*t - 4*x^2*t) * unit2

end
end Ericksen.AppendixJ.Third
