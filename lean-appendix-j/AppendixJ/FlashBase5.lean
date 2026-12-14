import AppendixJ.FlashCorrections

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem line5 : linePivot 5 = true := by decide +kernel
theorem plane5 : planePivot 5 = true := by decide +kernel

theorem piv5 : (linePivot 5 && planePivot 5) = true := by
  rw [line5,plane5]
  rfl

end
end Ericksen.AppendixJ.Collision
