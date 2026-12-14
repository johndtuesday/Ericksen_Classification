import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes16
import AppendixJ.ArcsTree592

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch592 : Step :=
  match corrections 592 with
  | [(_,w),(_,v)] => jet562.sub (.add (.scale w jet422) (.add (.scale v jet428) .zero))
  | _ => .zero

theorem identify592 : matchesRow branch592 (corrected 592) = true := by
  have e : matchesRow branch592 tree592 = true := by decide +kernel
  rw [share592] at e
  exact e

theorem third592 : VerifiedAt Axial.source592 3 Axial.source592.cubic := by
  refine ⟨branch592,identify592,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
