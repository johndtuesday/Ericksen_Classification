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

theorem onThree53 : onThree Axial.source53 = true := by
  have z : restricted (tree53.sub (adjust (corrections 53))) Axial.source53 = true := by
    simp only [restricted,← Fast.run_eq]
    decide +kernel
  rw [share53] at z
  exact z

end
end Ericksen.AppendixJ.Collision
