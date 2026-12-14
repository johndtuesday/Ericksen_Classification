import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree182

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem flat182 : flat Axial.source182 = true := by
  have h : initial (tree182.sub (adjust (corrections 182))) = true := by
    decide +kernel
  rw [share182] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
