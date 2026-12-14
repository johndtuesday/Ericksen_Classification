import AppendixJ.FlashCircuit
import AppendixJ.FlashSyntax

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-- Equality of syntax connects the calculation with shared subexpressions
to the full iterated derivative in the original system. -/
theorem shared : expanded = equation 298 := by
  apply same_ok
  decide +kernel

end
end Ericksen.AppendixJ.Collision
