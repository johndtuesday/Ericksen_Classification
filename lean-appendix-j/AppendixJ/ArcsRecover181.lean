import AppendixJ.ArcsProofV181_0
import AppendixJ.ArcsProofV181_1
import AppendixJ.ArcsProofV181_2
import AppendixJ.ArcsProofV181_3

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem panels181 : Panels Axial.source181 := by
  refine ⟨layout,?_⟩
  intro i
  fin_cases i
  · exact slice181_0
  · exact slice181_1
  · exact slice181_2
  · exact slice181_3

end
end Ericksen.AppendixJ.ArcJet
