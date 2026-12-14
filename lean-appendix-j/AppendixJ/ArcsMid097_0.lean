import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree97

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat97 : flat Axial.source97 = true := by
  have h : initial (tree97.sub (adjust (corrections 97))) = true := by
    decide +kernel
  rw [share97] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
