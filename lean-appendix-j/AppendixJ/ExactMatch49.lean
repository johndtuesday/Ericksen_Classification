import AppendixJ.ExactTable49
import AppendixJ.ExactCondition42
import AppendixJ.MinusComparison

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

theorem corrected49 (z : V) :
    restricted a (quad a z ∘ source s u) 49 = block49 a r z :=
  readH42 c hr z

omit hr in
theorem comparison49 : Entry s u a 8 := by
  intro z
  change Minus.denominator a (radius s a) 8 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 49 =
      Minus.value a (radius s a) z Minus.q49
  rw [corrected49 c rfl,c.m,c.p]
  exact plane49 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
