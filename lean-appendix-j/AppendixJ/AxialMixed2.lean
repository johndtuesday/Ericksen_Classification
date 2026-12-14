import AppendixJ.AxialMixed

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

theorem mixed_second : test Column.second mixed [] = true := by
  decide +kernel

end
end Ericksen.AppendixJ.Axial
