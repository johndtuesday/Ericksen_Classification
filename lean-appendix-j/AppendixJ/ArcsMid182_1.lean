import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree182

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem second182 : second Axial.source182 = true := by
  have h : quick onLine 2 (tree182.sub (adjust (corrections 182))) Axial.source182 Axial.source182.quadratic = true := by
    decide +kernel
  rw [share182] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
