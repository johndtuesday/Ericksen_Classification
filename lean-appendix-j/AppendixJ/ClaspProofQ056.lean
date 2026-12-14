import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree56

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem second56 : second Axial.source56 = true := by
  have h : quick onLine 2 tree56 Axial.source56 Axial.source56.quadratic = true := by
    decide +kernel
  rw [share56] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.Contact

--
