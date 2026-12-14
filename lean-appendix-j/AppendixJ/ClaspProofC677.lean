import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes26
import AppendixJ.ArcsTree677

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch677 : Step := jet740.sub (.original (adjust (corrections 677)))

theorem identify677 : matchesRow branch677 (corrected 677) = true := by
  have e : matchesRow branch677 (tree677.sub (adjust (corrections 677))) = true := by decide +kernel
  rw [share677] at e
  exact e

theorem third677 : VerifiedAt Axial.source677 3 Axial.source677.cubic := by
  refine ⟨branch677,identify677,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
