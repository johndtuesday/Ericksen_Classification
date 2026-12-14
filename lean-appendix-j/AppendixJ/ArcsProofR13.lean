import AppendixJ.ArcsShort
import AppendixJ.ArcsTree13

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem full13 : test onCurve 3 (corrected 13) Axial.source13 Axial.source13.cubic = true := by
  have h : test onCurve 3 (tree13.sub (adjust (corrections 13))) Axial.source13
      Axial.source13.cubic = true := by decide +kernel
  rw [share13] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
