import AppendixJ.ArcsShort
import AppendixJ.ArcsTree79

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem alongT6 : (List.range 4).all (check alongT (field 6)) = true := by
  have h : (List.range 4).all (check alongT tree79) = true := by decide +kernel
  rw [share79] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
