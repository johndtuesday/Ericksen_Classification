import AppendixJ.RadixDifference

namespace Ericksen.AppendixJ.Radix
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

theorem specialCheck12 : ∀ i : Fin 14, specialCheck i 12 = true := by
  decide +kernel

end Ericksen.AppendixJ.Radix
