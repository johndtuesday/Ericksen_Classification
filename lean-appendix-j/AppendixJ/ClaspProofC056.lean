import AppendixJ.ClaspCompare
import AppendixJ.ClaspProofNodes09
import AppendixJ.ArcsTree56

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def branch56 : Step :=
  match corrections 56 with
  | [(_,w),(_,v)] => jet329.sub (.add (.scale w jet422) (.add (.scale v jet428) .zero))
  | _ => .zero

theorem identify56 : matchesRow branch56 (corrected 56) = true := by
  have e : matchesRow branch56 tree56 = true := by decide +kernel
  rw [share56] at e
  exact e

theorem third56 : VerifiedAt Axial.source56 3 Axial.source56.cubic := by
  refine ⟨branch56,identify56,?_⟩
  decide +kernel

end
end Ericksen.AppendixJ.Contact
