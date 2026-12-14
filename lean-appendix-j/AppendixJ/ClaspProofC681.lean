import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes31
import AppendixJ.ArcsTree681

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch681 : Step := jet900.sub (.original (adjust (corrections 681)))

theorem identify681 : matchesRow branch681 (corrected 681) = true := by
  have e : matchesRow branch681 (tree681.sub (adjust (corrections 681))) = true := by decide +kernel
  rw [share681] at e
  exact e

theorem third681 : VerifiedAt Axial.source681 3 Axial.source681.cubic := by
  refine ⟨branch681,identify681,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
