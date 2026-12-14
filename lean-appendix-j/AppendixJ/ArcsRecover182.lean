import AppendixJ.ArcsProofV182_0
import AppendixJ.ArcsProofV182_1
import AppendixJ.ArcsProofV182_2
import AppendixJ.ArcsProofV182_3

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem panels182 : Panels Axial.source182 := by
  refine ⟨layout,?_⟩
  intro i
  fin_cases i
  · exact slice182_0
  · exact slice182_1
  · exact slice182_2
  · exact slice182_3

end
end Ericksen.AppendixJ.ArcJet
