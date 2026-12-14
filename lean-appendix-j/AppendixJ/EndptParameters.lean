import AppendixJ.EndptRing
import AppendixJ.EndptSpeed

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

/-- The simple spectrum supplies all three denominator conditions.
After eliminating u, the polynomial checker has exactly two parameters. -/
theorem parameters {s u : ℂ} (spec : Angle.Simple s u) :
    Check.Regular (Pivot.scale s u) s ∧ u = (s-1)/Pivot.scale s u+1 := by
  have hn : Pivot.scale s u ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr spec.s1) (sub_ne_zero.mpr spec.u1)
  have bn : Pivot.scale s u-1 ≠ 0 := by
    rw [Pivot.scale,div_sub_one (sub_ne_zero.mpr spec.u1),sub_sub_sub_cancel_right]
    exact div_ne_zero (sub_ne_zero.mpr spec.su) (sub_ne_zero.mpr spec.u1)
  refine ⟨⟨hn,spec.s0,bn⟩,?_⟩
  rw [Pivot.scale,div_div_eq_mul_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr spec.s1)]
  ring

end
end Ericksen.AppendixJ.Ends
