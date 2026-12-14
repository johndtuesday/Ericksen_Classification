import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree181

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem second181 : second Axial.source181 = true := by
  have h : quick onLine 2 (tree181.sub (adjust (corrections 181))) Axial.source181 Axial.source181.quadratic = true := by
    decide +kernel
  rw [share181] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
