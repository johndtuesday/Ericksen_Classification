import AppendixJ.BalanceScale
import AppendixJ.BalanceCancel0
import AppendixJ.BalanceCancel1
import AppendixJ.BalanceCancel2
import AppendixJ.BalanceThird
import AppendixJ.BalanceCancel4

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

local notation "W" => Fin 6 → ℂ
local notation "F" => Fin 7 → ℂ

/-- Each of the five coefficient columns is killed by the same vector. -/
theorem cancel (m p a : ℂ) (hm : m ≠ 0) (ha : a ≠ 0) (hr : a^2*p-1 ≠ 0)
    (i : Fin 5) : Polar.pairing (weights m p a) (chartTable m p a i) = 0 := by
  fin_cases i
  · exact cancel0 m p a ha hr
  · exact cancel1 m p a hr
  · exact cancel2 m p a hm ha hr
  · exact cancel3 m p a hm ha hr
  · exact cancel4 m p a hm ha hr

theorem compact (m p a : ℂ) (hm : m ≠ 0) (ha : a ≠ 0) (hr : a^2*p-1 ≠ 0)
    (y : F) : Polar.pairing (weights m p a) (predicted m p a y) = 0 := by
  simp only [predicted, map_sum, map_smul, cancel m p a hm ha hr, smul_zero,
    Finset.sum_const_zero]

/-- Killing the combinations is equivalent to killing the five columns.
Five of the original 28 directions already suffice for this table. -/
theorem five_iff (m p a : ℂ) (ha : a ≠ 0) (b : W) :
    (∀ i j, i ≤ j → Polar.pairing b (predicted m p a (Polar.probe i j)) = 0) ↔
    ∀ i, Polar.pairing b (chartTable m p a i) = 0 := by
  constructor
  · intro h i
    have e (y : F) :
        Polar.pairing b (predicted m p a y) =
          ∑ j, products m a y j * Polar.pairing b (chartTable m p a j) := by
      simp [predicted,smul_eq_mul]
    fin_cases i
    · have t := h 1 3 (by decide)
      rw [e] at t
      simpa [Fin.sum_univ_succ,products,Polar.probe,Polar.axis,ha] using t
    · have t := h 3 6 (by decide)
      rw [e] at t
      simpa [Fin.sum_univ_succ,products,Polar.probe,Polar.axis] using t
    · have t := h 1 5 (by decide)
      rw [e] at t
      simpa [Fin.sum_univ_succ,products,Polar.probe,Polar.axis] using t
    · have t := h 2 5 (by decide)
      rw [e] at t
      simpa [Fin.sum_univ_succ,products,Polar.probe,Polar.axis] using t
    · have t := h 5 6 (by decide)
      rw [e] at t
      simpa [Fin.sum_univ_succ,products,Polar.probe,Polar.axis] using t
  · intro h i j _
    simp only [predicted,map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]

theorem original (m d a : ℂ) (hm : m ≠ 0) (ha : a ≠ 0)
    (hr : a^2*((1+m*d+d)*m)-1 ≠ 0) (y : F) :
    Polar.pairing (Polar.proposed (1+m*d+d) (1+m*d) a)
      (predicted m ((1+m*d+d)*m) a y) = 0 :=
  rescale m d a hm _ (compact _ _ _ hm ha hr y)

end
end Ericksen.AppendixJ.Balance
