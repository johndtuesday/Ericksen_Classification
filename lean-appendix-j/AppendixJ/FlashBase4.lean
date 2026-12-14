import AppendixJ.FlashCorrections

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem line4 : linePivot 4 = true := by decide +kernel
theorem plane4 : planePivot 4 = true := by decide +kernel

theorem piv4 : (linePivot 4 && planePivot 4) = true := by
  rw [line4,plane4]
  rfl

end
end Ericksen.AppendixJ.Collision
