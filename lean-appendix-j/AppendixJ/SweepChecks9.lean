import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

theorem at9 : verifiedAt 9 := by
  unfold verifiedAt
  decide +kernel

theorem at10 : verifiedAt 10 := by
  unfold verifiedAt
  decide +kernel

theorem at11 : verifiedAt 11 := by
  unfold verifiedAt
  decide +kernel

end
end Ericksen.AppendixJ.Sweep
