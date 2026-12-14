import AppendixJ.JetTables

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

open Jet
/-- Homogenize only the first argument, which contains the reciprocal of s. -/
def poly (s u : ℝ) :=
  ∑ i, (ordinaryCoeff i : ℝ)*(1-s)^(ordinaryExponent i).1*
    (u-1)^(ordinaryExponent i).2*s^(12-(ordinaryExponent i).1)

theorem exponents : ∀ i, (ordinaryExponent i).1 ≤ 12 := by decide

theorem chamber_eq (s u : ℝ) (hs : s ≠ 0) :
    poly s u = s^12*chamber (1/s-1) (u-1) := by
  simp only [poly,chamber,chamberValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : 1/s-1 = (1-s)/s := by field_simp
  rw [e,div_pow,← Nat.sub_add_cancel (exponents i),pow_add]
  field_simp
  ring

end
end Ericksen.AppendixJ.Balance
