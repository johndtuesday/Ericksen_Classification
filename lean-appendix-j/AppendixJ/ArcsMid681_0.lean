import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree681

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat681 : flat Axial.source681 = true := by
  have h : initial (tree681.sub (adjust (corrections 681))) = true := by
    decide +kernel
  rw [share681] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
