import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes11
import AppendixJ.ArcsTree178

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch178 : Step :=
  match corrections 178 with
  | [(_,w),(_,v)] => jet468.sub (.add (.scale w jet422) (.add (.scale v jet428) .zero))
  | _ => .zero

theorem identify178 : matchesRow branch178 (corrected 178) = true := by
  have e : matchesRow branch178 tree178 = true := by decide +kernel
  rw [share178] at e
  exact e

theorem third178 : VerifiedAt Axial.source178 3 Axial.source178.cubic := by
  refine ⟨branch178,identify178,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
