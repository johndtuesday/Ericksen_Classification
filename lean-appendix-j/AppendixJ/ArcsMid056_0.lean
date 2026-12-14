import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree56

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat56 : flat Axial.source56 = true := by
  have h : initial tree56 = true := by
    decide +kernel
  rw [share56] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
