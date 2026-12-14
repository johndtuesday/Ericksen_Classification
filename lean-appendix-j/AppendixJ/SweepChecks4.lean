import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

theorem at4 : verifiedAt 4 := by
  unfold verifiedAt
  decide +kernel

theorem at5 : verifiedAt 5 := by
  unfold verifiedAt
  decide +kernel

theorem at6 : verifiedAt 6 := by
  unfold verifiedAt
  decide +kernel

theorem at7 : verifiedAt 7 := by
  unfold verifiedAt
  decide +kernel

theorem at8 : verifiedAt 8 := by
  unfold verifiedAt
  decide +kernel

end
end Ericksen.AppendixJ.Sweep
