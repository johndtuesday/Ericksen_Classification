import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree592

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem right592 : right Axial.source592 = true := by
  have h : quick alongT 4 tree592 Axial.source592 (edge false Axial.source592.axesValues) = true := by
    decide +kernel
  rw [share592] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
