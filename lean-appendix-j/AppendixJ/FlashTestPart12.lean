import AppendixJ.FlashCuts

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem part12 : examine curve12 Axial.source298.quadratic = true := by
  simp only [examine,← Fast.run_eq]
  decide +kernel

end
end Ericksen.AppendixJ.Collision

