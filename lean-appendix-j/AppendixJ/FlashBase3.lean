import AppendixJ.FlashCorrections

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem piv3 : (linePivot 3 && planePivot 3) = true := by
  decide +kernel


end
end Ericksen.AppendixJ.Collision
