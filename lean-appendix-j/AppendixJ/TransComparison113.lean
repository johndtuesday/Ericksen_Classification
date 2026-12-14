import AppendixJ.TransSample
import AppendixJ.BalanceTable
import AppendixJ.TransRestrict113
import AppendixJ.TransRestrict0
import AppendixJ.TransRestrict7
import AppendixJ.TransRestrict18
import AppendixJ.TransRestrict52
import AppendixJ.TransRestrict79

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

theorem cancel113 (hm : m ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    slice113 m p a y -
      (∑ i, Polar.corrections m p a 113 i *
        (![slice0 m p a y,slice7 m p a y,slice18 m p a y,0,0,
          slice52 m p a y,slice79 m p a y] : Fin 7 → ℂ) i) =
      Balance.predicted m p a y 4 := by
  simp [Balance.predicted,Fin.sum_univ_succ,Balance.products,Balance.chartTable,smul_eq_mul,
    Balance.column0,Balance.column1,Balance.column2,Balance.column3,Balance.column4,
    Polar.corrections,slice113,slice0,slice7,slice18,slice52,slice79]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ hm
  have unit1 := mul_inv_cancel₀ hp
  have unit5 := mul_inv_cancel₀ ha
  have unit6 := mul_inv_cancel₀ hr
  linear_combination
    (-8*a*y 2*y 5 + 36*a*y 4*y 5 + 8*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 8*(m⁻¹)*(p⁻¹)*y 1*y 5 +
    8*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 8*(m⁻¹)*y 1*y 5 + 36*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    36*(p⁻¹)*(a⁻¹)*y 4*y 5 - 4*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 0*y 5 + 16*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    16*(p⁻¹)*y 1*y 5 - 12*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 12*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 12*(a⁻¹)*y
    2*y 5 - 12*(a⁻¹)*y 4*y 5 - 4*((p*a^2 - 1)⁻¹)*y 0*y 5 + 28*((p*a^2 - 1)⁻¹)*y 1*y 5 + 12*((p*a^2 -
    1)⁻¹)*y 5*y 6 - 4*y 0*y 5 + 44*y 1*y 5 + 12*y 5*y 6) * unit0 +
    (-16*m^2*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 16*m^2*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    82*m*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 84*m*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    120*a^2*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 16*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    16*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 120*a^2*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    66*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 68*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 16*a^2*((p*a^2 -
    1)⁻¹)*y 1*y 5 + 16*a^2*((p*a^2 - 1)⁻¹)*y 5*y 6) * unit1 +
    (12*p*m*a^3*((p*a^2 - 1)⁻¹)*y 2*y 5 + 12*p*m*a^3*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*p*a^3*((p*a^2 - 1)⁻¹)*y 2*y
    5 + 12*p*a^3*((p*a^2 - 1)⁻¹)*y 4*y 5 - 110*m*a*((p*a^2 - 1)⁻¹)*y 2*y 5 - 96*m*a*((p*a^2 - 1)⁻¹)*y
    4*y 5 - 96*m*a*y 2*y 3 - 16*m*a*y 2*y 5 - 96*m*a*y 3*y 4 + 14*m*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    14*m*((p*a^2 - 1)⁻¹)*y 5*y 6 + 32*m*y 1*y 3 + 14*m*y 1*y 5 + 14*m*y 5*y 6 + 32*a^2*y 1*y 3 -
    168*a*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 48*a*(m⁻¹)*(p⁻¹)*y 4*y 5 - 168*a*(p⁻¹)*((p*a^2 - 1)⁻¹)*y
    4*y 5 - 48*a*(p⁻¹)*y 4*y 5 - 110*a*((p*a^2 - 1)⁻¹)*y 2*y 5 - 96*a*((p*a^2 - 1)⁻¹)*y 4*y 5 - 16*a*y
    2*y 5 + 56*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 56*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 +
    56*(m⁻¹)*(p⁻¹)*y 1*y 5 + 56*(m⁻¹)*(p⁻¹)*y 5*y 6 + 56*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    56*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 56*(p⁻¹)*y 1*y 5 + 56*(p⁻¹)*y 5*y 6 + 14*((p*a^2 - 1)⁻¹)*y 1*y 5
    + 14*((p*a^2 - 1)⁻¹)*y 5*y 6 + 14*y 1*y 5 + 14*y 5*y 6) * unit5 +
    (16*m^2*(p⁻¹)*(a⁻¹)*y 2*y 5 + 16*m^2*(p⁻¹)*(a⁻¹)*y 4*y 5 - 20*m^2*(a⁻¹)*y 2*y 5 - 20*m^2*(a⁻¹)*y 4*y 5 +
    12*m*a*y 2*y 5 + 12*m*a*y 4*y 5 + 82*m*(p⁻¹)*(a⁻¹)*y 2*y 5 + 84*m*(p⁻¹)*(a⁻¹)*y 4*y 5 - 4*m*(a⁻¹)*y
    2*y 5 - 4*m*(a⁻¹)*y 4*y 5 + 12*a*y 2*y 5 + 12*a*y 4*y 5 + 120*(m⁻¹)*(p⁻¹)^2*(a⁻¹)*y 4*y 5 -
    16*(m⁻¹)*(p⁻¹)*y 1*y 5 - 16*(m⁻¹)*(p⁻¹)*y 5*y 6 + 120*(p⁻¹)^2*(a⁻¹)*y 4*y 5 + 66*(p⁻¹)*(a⁻¹)*y 2*y 5
    + 68*(p⁻¹)*(a⁻¹)*y 4*y 5 - 16*(p⁻¹)*y 1*y 5 - 16*(p⁻¹)*y 5*y 6 + 16*(a⁻¹)*y 2*y 5 + 16*(a⁻¹)*y 4*y 5) * unit6


theorem square113 {s u : ℝ} (c : Chart s u a) (y : F) :
    (Polar.readings c).square y 4 = Balance.predicted (gap s u) (ratio s u) a y 4 := by
  have d := Pencil.coordinates c
  rw [corrected_value,← cancel113 d.hm d.hp c.nz c.minus]
  simp [cubicIndices,Polar.w,Polar.corrections,Fin.sum_univ_succ,selected,
    restrict113 d c.nz c.minus,restrict0 d c.nz c.minus,restrict7 d c.nz c.minus,restrict18 d c.nz c.minus,restrict52 d c.nz c.minus,restrict79 d c.nz c.minus]

end
end Ericksen.AppendixJ.Transverse
