import AppendixJ.FlashCorrections
import AppendixJ.FlashFast

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem onThree32 : onThree Axial.source32 = true := by
  simp only [onThree,restricted,← Fast.run_eq]
  decide +kernel


end
end Ericksen.AppendixJ.Collision
