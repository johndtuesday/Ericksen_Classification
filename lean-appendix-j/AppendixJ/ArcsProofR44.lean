import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree44

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem full44 : test onCurve 3 (corrected 44) Axial.source44 Axial.source44.cubic = true := by
  have h : quick onCurve 3 (tree44.sub (adjust (corrections 44))) Axial.source44
      Axial.source44.cubic = true := by decide +kernel
  rw [share44] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
