import AppendixJ.ArcsShort
import AppendixJ.ArcsTree55

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem alongX5 : (List.range 4).all (check alongX (field 5)) = true := by
  have h : (List.range 4).all (check alongX tree55) = true := by decide +kernel
  rw [share55] at h
  exact h

end
end Ericksen.AppendixJ.ArcJet
