import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

theorem at12 : verifiedAt 12 := by
  unfold verifiedAt
  decide +kernel

end
end Ericksen.AppendixJ.Sweep
