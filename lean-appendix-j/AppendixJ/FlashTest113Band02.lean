import AppendixJ.FlashProbe113

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem band113_02 : probe113 curve02 terms113_02 = true := by
  simp only [probe113,← Fast.run_eq]
  decide +kernel

end
end Ericksen.AppendixJ.Collision
