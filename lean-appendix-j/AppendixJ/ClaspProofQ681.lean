import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree681

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem second681 : second Axial.source681 = true := by
  have h : quick onLine 2 (tree681.sub (adjust (corrections 681))) Axial.source681 Axial.source681.quadratic = true := by
    decide +kernel
  rw [share681] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.Contact
--
