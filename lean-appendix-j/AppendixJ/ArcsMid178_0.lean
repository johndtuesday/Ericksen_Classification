import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree178

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat178 : flat Axial.source178 = true := by
  have h : initial tree178 = true := by
    decide +kernel
  rw [share178] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
