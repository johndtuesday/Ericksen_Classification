import AppendixJ.TransSample
import AppendixJ.BalanceTable
import AppendixJ.TransRestrict80
import AppendixJ.TransRestrict0
import AppendixJ.TransRestrict7
import AppendixJ.TransRestrict18

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem cancel80 (hp : p ≠ 0) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    slice80 m p a y -
      (∑ i, Polar.corrections m p a 80 i *
        (![slice0 m p a y,slice7 m p a y,slice18 m p a y,0,0,
          0,0] : Fin 7 → ℂ) i) =
      Balance.predicted m p a y 3 := by
  simp [Balance.predicted,Fin.sum_univ_succ,Balance.products,Balance.chartTable,smul_eq_mul,
    Balance.column0,Balance.column1,Balance.column2,Balance.column3,Balance.column4,
    Polar.corrections,slice80,slice0,slice7,slice18]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ hp
  have unit5 := mul_inv_cancel₀ ha
  have unit6 := mul_inv_cancel₀ hr
  linear_combination
    (-10*a^2*(m⁻¹)^2*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 10*a^2*(m⁻¹)^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    20*a^2*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 34*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    14*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 10*a^2*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    24*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 14*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6) * unit1 +
    (18*m*((p*a^2 - 1)⁻¹)*y 2*y 5 + 14*m*((p*a^2 - 1)⁻¹)*y 4*y 5 + 100*m*y 2*y 3 + 24*m*y 2*y 5 + 100*m*y 3*y
    4 + 20*m*y 4*y 5 - 10*a*(m⁻¹)^2*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 10*a*(m⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y 5
    - 20*a*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 34*a*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 14*a*(m⁻¹)*((p*a^2
    - 1)⁻¹)*y 5*y 6 - 10*a*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 24*a*((p*a^2 - 1)⁻¹)*y 1*y 5 - 14*a*((p*a^2 -
    1)⁻¹)*y 5*y 6 + 42*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 42*(m⁻¹)*(p⁻¹)*y 4*y 5 + 42*(p⁻¹)*((p*a^2 -
    1)⁻¹)*y 4*y 5 + 42*(p⁻¹)*y 4*y 5 + 18*((p*a^2 - 1)⁻¹)*y 2*y 5 + 14*((p*a^2 - 1)⁻¹)*y 4*y 5 + 24*y
    2*y 5 + 20*y 4*y 5) * unit5 +
    (10*(m⁻¹)^2*(p⁻¹)^2*(a⁻¹)*y 1*y 5 + 10*(m⁻¹)^2*(p⁻¹)*(a⁻¹)*y 1*y 5 + 20*(m⁻¹)*(p⁻¹)^2*(a⁻¹)*y 1*y 5 +
    34*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 1*y 5 + 14*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 5*y 6 + 10*(p⁻¹)^2*(a⁻¹)*y 1*y 5 +
    24*(p⁻¹)*(a⁻¹)*y 1*y 5 + 14*(p⁻¹)*(a⁻¹)*y 5*y 6) * unit6


theorem square80 {s u : ℝ} (c : Chart s u a) (y : F) :
    (Polar.readings c).square y 3 = Balance.predicted (gap s u) (ratio s u) a y 3 := by
  have d := Pencil.coordinates c
  rw [corrected_value,← cancel80 d.hp c.nz c.minus]
  simp [cubicIndices,Polar.w,Polar.corrections,Fin.sum_univ_succ,selected,
    restrict80 d c.nz c.minus,restrict0 d c.nz c.minus,restrict7 d c.nz c.minus,restrict18 d c.nz c.minus]

end
end Ericksen.AppendixJ.Transverse
