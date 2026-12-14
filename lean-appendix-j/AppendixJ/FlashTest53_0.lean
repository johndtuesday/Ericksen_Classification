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

theorem noLinear53 : noLinear Axial.source53 = true := by
  have z : ((extract start (tree53.sub (adjust (corrections 53))) 0).check && (extract start (tree53.sub (adjust (corrections 53))) 1).check) = true := by
    simp only [← Fast.run_eq]
    decide +kernel
  rw [share53] at z
  exact z

end
end Ericksen.AppendixJ.Collision
