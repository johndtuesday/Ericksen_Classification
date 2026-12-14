import AppendixJ.ArcsShort
import AppendixJ.ArcsTree156

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}
theorem cube156 : test onCurve 3 (corrected 156) Axial.source156 Axial.source156.cubic = true := by
  have h : test onCurve 3 (tree156.sub (adjust (corrections 156))) Axial.source156
      Axial.source156.cubic = true := by decide +kernel
  rw [share156] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
