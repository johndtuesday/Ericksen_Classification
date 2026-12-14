import AppendixJ.FlashCorrections

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem piv2 : (linePivot 2 && planePivot 2) = true := by
  decide +kernel


end
end Ericksen.AppendixJ.Collision
