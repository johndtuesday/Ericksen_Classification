import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree130

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat130 : flat Axial.source130 = true := by
  have h : initial (tree130.sub (adjust (corrections 130))) = true := by
    decide +kernel
  rw [share130] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
