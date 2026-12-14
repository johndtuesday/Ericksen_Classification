import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree681

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem right681 : right Axial.source681 = true := by
  have h : quick alongT 4 (tree681.sub (adjust (corrections 681))) Axial.source681 (edge false Axial.source681.axesValues) = true := by
    decide +kernel
  rw [share681] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
