import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

theorem at0 : verifiedAt 0 := by
  unfold verifiedAt
  decide +kernel

theorem at1 : verifiedAt 1 := by
  unfold verifiedAt
  decide +kernel

theorem at2 : verifiedAt 2 := by
  unfold verifiedAt
  decide +kernel

end
end Ericksen.AppendixJ.Sweep
