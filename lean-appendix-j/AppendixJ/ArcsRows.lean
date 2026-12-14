import AppendixJ.ArcsLift
import AppendixJ.ArcsLight13
import AppendixJ.ArcsProofR13
import AppendixJ.ArcsLight24
import AppendixJ.ArcsProofR24
import AppendixJ.ArcsLight41
import AppendixJ.ArcsProofR41
import AppendixJ.ArcsLight44
import AppendixJ.ArcsProofR44

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Source PivotGraph Entry extend source)
variable (b : Place s u a) (H : PivotGraph s u a)
include b

theorem entry13 : Entry (extend H) 1 :=
  resolved b pivots_checked H 1
    ⟨noLinear13,onTwo13,onThree13,full13,left13,right13⟩

theorem entry24 : Entry (extend H) 2 :=
  resolved b pivots_checked H 2
    ⟨noLinear24,onTwo24,onThree24,full24,left24,right24⟩

theorem entry41 : Entry (extend H) 4 :=
  resolved b pivots_checked H 4
    ⟨noLinear41,onTwo41,onThree41,full41,left41,right41⟩

theorem entry44 : Entry (extend H) 5 :=
  resolved b pivots_checked H 5
    ⟨noLinear44,onTwo44,onThree44,full44,left44,right44⟩

theorem first_rows (i : Fin 21) (hi : i.val ≤ 6 ∨ ¬ needed i) : Entry (extend H) i := by
  by_cases e : needed i
  · have c : i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 := by
      have j : ∀ i : Fin 21, i.val ≤ 6 → needed i → i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 := by
        decide +kernel
      exact j i (hi.resolve_right (not_not.mpr e)) e
    rcases c with rfl | rfl | rfl | rfl
    · exact entry13 b H
    · exact entry24 b H
    · exact entry41 b H
    · exact entry44 b H
  · exact initial_rows b H i e

end
end Ericksen.AppendixJ.ArcJet
