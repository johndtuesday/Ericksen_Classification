import AppendixJ.RadixChecks
import AppendixJ.SweepTriangular

namespace Ericksen.AppendixJ.Radix
open Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def leftMatrix : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of multiplier

set_option maxHeartbeats 12000000 in
theorem pivots :
    (∀ i : Fin 14, pivot i.castSucc ≠ 0) ∧
    (∀ i j : Fin 14, i < j → multiplier i j = 0) ∧
    (∀ i : Fin 14, multiplier i i = pivot i.castSucc) := by
  decide +kernel

/-- This use of the triangular product does not assume that any
division used in constructing the multipliers was exact. -/
theorem evaluated : numbers.det = pivot (Fin.last 14) := by
  apply Sweep.triangular numbers leftMatrix pivot
  · rfl
  · exact pivots.1
  · exact fun i j h => pivots.2.1 i j h
  · exact pivots.2.2
  · intro i j le
    have h := checked i j le
    rw [dot_eq] at h
    rw [Matrix.mul_apply]
    exact h

end
end Ericksen.AppendixJ.Radix
