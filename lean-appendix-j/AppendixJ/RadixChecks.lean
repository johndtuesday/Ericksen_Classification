import AppendixJ.RadixCompute

namespace Ericksen.AppendixJ.Radix
open Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

set_option maxHeartbeats 12000000 in
theorem checked : ∀ i : Fin 14, products i := by
  unfold products
  decide +kernel

end
end Ericksen.AppendixJ.Radix
