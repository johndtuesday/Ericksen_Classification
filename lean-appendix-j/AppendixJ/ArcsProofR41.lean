import AppendixJ.ArcsShort
import AppendixJ.ArcsTree41

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem full41 : test onCurve 3 (corrected 41) Axial.source41 Axial.source41.cubic = true := by
  have h : test onCurve 3 (tree41.sub (adjust (corrections 41))) Axial.source41
      Axial.source41.cubic = true := by decide +kernel
  rw [share41] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
