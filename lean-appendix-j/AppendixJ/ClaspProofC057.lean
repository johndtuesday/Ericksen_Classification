import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes09
import AppendixJ.ArcsTree57

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch57 : Step :=
  match corrections 57 with
  | [(_,w),(_,v)] => jet440.sub (.add (.scale w jet422) (.add (.scale v jet428) .zero))
  | _ => .zero

theorem identify57 : matchesRow branch57 (corrected 57) = true := by
  have e : matchesRow branch57 tree57 = true := by decide +kernel
  rw [share57] at e
  exact e

theorem third57 : VerifiedAt Axial.source57 3 Axial.source57.cubic := by
  refine ⟨branch57,identify57,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
