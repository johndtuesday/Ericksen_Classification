import AppendixJ.ArcsData

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem alongT1 : through alongT 1 4 = true := by
  simp only [through,vanishes,← Fast.run_eq]
  decide +kernel

end
end Ericksen.AppendixJ.ArcJet
