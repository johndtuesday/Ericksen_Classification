import AppendixJ.MinusLast
import AppendixJ.MinusFlow
import AppendixJ.MinusDefect

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (spec : Angle.Simple s u)
include spec

/-- First variation of the complete list used by the two sections. -/
theorem first : First s u := by
  intro a i hi
  have f := Normal.forcing spec a
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|⟨j,rfl⟩
  · exact lower0 spec a
  · exact seed7 spec a
  · exact seed18 spec a
  · exact seed40 spec a
  · exact seed44 spec a
  · exact seed192 spec a
  · exact seed52 spec a
  fin_cases j
  · exact lower3 spec a
  · exact lower5 spec a
  · exact block s u a 26 (by unfold pivot; decide) (flat19 spec a)
  · exact block s u a 32 (by unfold pivot; decide) (flat25 spec a)
  · exact block s u a 37 (by unfold pivot; decide) (flat30 spec a)
  · exact block s u a 41 (by unfold pivot; decide) (flat34 spec a)
  · exact block s u a 43 (by unfold pivot; decide) (flat36 spec a)
  · exact block s u a 47 (by unfold pivot; decide) (flat40 spec a)
  · exact block s u a 49 (by unfold pivot; decide) (flat42 spec a)
  · exact seed56 spec a
  · exact seed79 spec a
  · exact block s u a 105 (by unfold pivot; decide) (flat_next f (grade8 _ _) (flat8 spec a) 2)
  · exact block s u a 156 (by unfold pivot; decide) (flat_next f (grade25 _ _) (flat25 spec a) 2)
  · exact block s u a 171 (by unfold pivot; decide) (flat_next f (grade30 _ _) (flat30 spec a) 2)
  · exact seed178 spec a
  · exact seed179 spec a
  · exact block s u a 181 (by unfold pivot; decide) (flat_next f (grade34 _ _) (flat34 spec a) 0)
  · exact block s u a 182 (by unfold pivot; decide) (flat_next f (grade34 _ _) (flat34 spec a) 1)
  · exact block s u a 187 (by unfold pivot; decide) (flat_next f (grade36 _ _) (flat36 spec a) 0)
  · exact block s u a 188 (by unfold pivot; decide) (flat_next f (grade36 _ _) (flat36 spec a) 1)
  · exact block s u a 198 (by unfold pivot; decide) (flat198 spec a)
  · exact seed213 spec a

end
end Ericksen.AppendixJ.Minus
