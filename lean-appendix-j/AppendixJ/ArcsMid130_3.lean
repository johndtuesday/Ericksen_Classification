import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree130

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem left130 : left Axial.source130 = true := by
  have h : quick alongX 4 (tree130.sub (adjust (corrections 130))) Axial.source130 (edge true Axial.source130.axesValues) = true := by
    decide +kernel
  rw [share130] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
