import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree677

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat677 : flat Axial.source677 = true := by
  have h : initial (tree677.sub (adjust (corrections 677))) = true := by
    decide +kernel
  rw [share677] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
