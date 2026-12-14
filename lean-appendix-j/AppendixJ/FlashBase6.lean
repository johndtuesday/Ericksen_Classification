import AppendixJ.FlashCorrections
import AppendixJ.FlashFast

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem line6 : linePivot 6 = true := by
  simp only [linePivot,planePivot,← Fast.run_eq]
  decide +kernel
theorem plane6 : planePivot 6 = true := by
  simp only [linePivot,planePivot,← Fast.run_eq]
  decide +kernel

theorem piv6 : (linePivot 6 && planePivot 6) = true := by
  rw [line6,plane6]
  rfl

end
end Ericksen.AppendixJ.Collision
