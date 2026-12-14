import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree181

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat181 : flat Axial.source181 = true := by
  have h : initial (tree181.sub (adjust (corrections 181))) = true := by
    decide +kernel
  rw [share181] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
