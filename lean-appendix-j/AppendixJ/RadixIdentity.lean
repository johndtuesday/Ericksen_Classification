import AppendixJ.RadixEliminate
import AppendixJ.RadixEquality
import AppendixJ.RadixBudget

namespace Ericksen.AppendixJ.Radix
open Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem encoded : model base outer = (Int.castRingHom ℝ).mapMatrix numbers := by
  ext i j
  exact (Form.cast base outer (entry i j)).symm

attribute [local irreducible] model pivot numbers rhs answer outer base

theorem zero : (model base outer).det * ((outer:ℝ)-1)^12 - answer base outer = 0 := by
  rw [encoded, ← RingHom.map_det, ← rhs_real, evaluated]
  exact sub_eq_zero.mpr (by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_one] using
      congrArg (fun x : ℤ => (x:ℝ)) exact_value)

theorem all_reals (x y : ℝ) : (model x y).det * (y-1)^12 = answer x y := by
  have h := (lhs_bound.sub rhs_bound).unique base 64
    (by decide +kernel) (by decide) (by simpa only [outer] using zero) x y
  exact sub_eq_zero.mp h

end
end Ericksen.AppendixJ.Radix
