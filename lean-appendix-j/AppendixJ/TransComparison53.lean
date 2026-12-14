import AppendixJ.TransSample
import AppendixJ.BalanceTable
import AppendixJ.TransRestrict53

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

theorem cancel53 (ha : a ≠ 0) (y : F) :
    slice53 m p a y =
      Balance.predicted m p a y 2 := by
  simp [Balance.predicted,Fin.sum_univ_succ,Balance.products,Balance.chartTable,smul_eq_mul,
    Balance.column0,Balance.column1,Balance.column2,Balance.column3,Balance.column4,
    slice53]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit5 := mul_inv_cancel₀ ha
  linear_combination
    (-4*a*y 2*y 5 - 4*a*y 4*y 5) * unit5


theorem square53 {s u : ℝ} (c : Chart s u a) (y : F) :
    (Polar.readings c).square y 2 = Balance.predicted (gap s u) (ratio s u) a y 2 := by
  have d := Pencil.coordinates c
  rw [corrected_value,← cancel53 c.nz]
  simp [cubicIndices,Polar.w,Polar.corrections,Fin.sum_univ_succ,selected,
    restrict53 d c.nz c.minus]

end
end Ericksen.AppendixJ.Transverse
