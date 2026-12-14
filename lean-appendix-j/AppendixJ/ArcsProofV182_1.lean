import AppendixJ.ArcsTree182
import AppendixJ.ArcsPartition

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem slice182_1 : panel Axial.source182 (removeGroup layout 1) (corrected 182) = true := by
  have h : panel Axial.source182 (removeGroup layout 1) (tree182.sub (adjust (corrections 182))) = true := by decide +kernel
  rw [share182] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
