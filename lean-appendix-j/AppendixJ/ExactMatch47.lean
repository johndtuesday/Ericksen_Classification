import AppendixJ.ExactTable47
import AppendixJ.ExactCondition40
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

theorem corrected47 (z : V) :
    restricted a (quad a z ∘ source s u) 47 = block47 a r z :=
  readH40 c hr z

omit hr in
theorem comparison47 : Entry s u a 7 := by
  intro z
  change Minus.denominator a (radius s a) 7 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 47 =
      Minus.value a (radius s a) z Minus.q47
  rw [corrected47 c rfl,c.m,c.p]
  exact plane47 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
