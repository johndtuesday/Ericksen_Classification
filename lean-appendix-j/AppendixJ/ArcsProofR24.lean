import AppendixJ.ArcsShort
import AppendixJ.ArcsTree24

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem full24 : test onCurve 3 (corrected 24) Axial.source24 Axial.source24.cubic = true := by
  have h : test onCurve 3 (tree24.sub (adjust (corrections 24))) Axial.source24
      Axial.source24.cubic = true := by decide +kernel
  rw [share24] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
