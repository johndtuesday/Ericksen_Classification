import AppendixJ.RadixCompute
import AppendixJ.RadixChamber

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/- The signed evaluation of the last pivot agrees with the printed
chamber expression, including the common power on the left. -/
set_option maxHeartbeats 9000000 in
theorem exact_value : pivot (Fin.last 14) * (outer-1)^12 = rhs := by
  decide +kernel

end
end Ericksen.AppendixJ.Radix
