import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree57

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem right57 : right Axial.source57 = true := by
  have h : quick alongT 4 tree57 Axial.source57 (edge false Axial.source57.axesValues) = true := by
    decide +kernel
  rw [share57] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
