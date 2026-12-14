import AppendixJ.ArcsTree181
import AppendixJ.ArcsPartition

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem slice181_0 : panel Axial.source181 (removeGroup layout 0) (corrected 181) = true := by
  have h : panel Axial.source181 (removeGroup layout 0) (tree181.sub (adjust (corrections 181))) = true := by decide +kernel
  rw [share181] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
