import AppendixJ.AxialAxes

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

theorem axes_third : test Column.third axes [] = true := by
  decide +kernel

end
end Ericksen.AppendixJ.Axial
