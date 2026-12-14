import AppendixJ.ExactTable187
import AppendixJ.ExactSpatial0_36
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

theorem corrected187 (z : V) :
    restricted a (quad a z ∘ source s u) 187 = block187 a r z :=
  readDv0_36 c hr z

omit hr in
theorem comparison187 : Entry s u a 18 := by
  intro z
  change Minus.denominator a (radius s a) 18 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 187 =
      Minus.value a (radius s a) z Minus.q187
  rw [corrected187 c rfl,c.m,c.p]
  exact plane187 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
