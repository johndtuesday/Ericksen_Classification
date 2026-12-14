import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree677

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem second677 : second Axial.source677 = true := by
  have h : quick onLine 2 (tree677.sub (adjust (corrections 677))) Axial.source677 Axial.source677.quadratic = true := by
    decide +kernel
  rw [share677] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.Contact
