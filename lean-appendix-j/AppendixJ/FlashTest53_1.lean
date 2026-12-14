import AppendixJ.FlashCorrections
import AppendixJ.FlashFast
import AppendixJ.FlashTree53

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem onTwo53 : onTwo Axial.source53 = true := by
  have z : quadratic (tree53.sub (adjust (corrections 53))) Axial.source53 = true := by
    simp only [quadratic,← Fast.run_eq]
    decide +kernel
  rw [share53] at z
  exact z

end
end Ericksen.AppendixJ.Collision
