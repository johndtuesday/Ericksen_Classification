import AppendixJ.ArcsVerify
import AppendixJ.ArcsProofP0_0
import AppendixJ.ArcsProofP0_1
import AppendixJ.ArcsProofP0_2
import AppendixJ.ArcsProofP1_0
import AppendixJ.ArcsProofP1_1
import AppendixJ.ArcsProofP1_2
import AppendixJ.ArcsProofP2_0
import AppendixJ.ArcsProofP2_1
import AppendixJ.ArcsProofP2_2
import AppendixJ.ArcsProofP3_0
import AppendixJ.ArcsProofP3_1
import AppendixJ.ArcsProofP3_2
import AppendixJ.ArcsProofP4_0
import AppendixJ.ArcsProofP4_1
import AppendixJ.ArcsProofP4_2
import AppendixJ.ArcsProofP5_0
import AppendixJ.ArcsProofP5_1
import AppendixJ.ArcsProofP5_2
import AppendixJ.ArcsProofP6_0
import AppendixJ.ArcsProofP6_1
import AppendixJ.ArcsProofP6_2
import AppendixJ.ArcsProof3_0
import AppendixJ.ArcsProof3_1
import AppendixJ.ArcsProof3_2
import AppendixJ.ArcsProof156_0
import AppendixJ.ArcsProof156_1
import AppendixJ.ArcsProof156_2

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (PivotGraph Entry extend)
theorem pivots_checked : PivotChecks := by
  intro i
  fin_cases i
  · exact ⟨Or.inl onCurve0, Or.inl alongX0, Or.inl alongT0⟩
  · exact ⟨Or.inl onCurve1, Or.inl alongX1, Or.inl alongT1⟩
  · exact ⟨Or.inl onCurve2, Or.inl alongX2, Or.inl alongT2⟩
  · exact ⟨Or.inl onCurve3, Or.inl alongX3, Or.inl alongT3⟩
  · exact ⟨Or.inr onCurve4, Or.inl alongX4, Or.inr alongT4⟩
  · exact ⟨Or.inr onCurve5, Or.inr alongX5, Or.inr alongT5⟩
  · exact ⟨Or.inr onCurve6, Or.inr alongX6, Or.inr alongT6⟩

variable (b : Place s u a) (H : PivotGraph s u a)
include b

theorem first_shared : Upper H 0 :=
  upper b pivots_checked H 0 noLinear3 ⟨cube3,xTest3,tTest3⟩

theorem last_shared : Upper H 13 :=
  ⟨degree_three b pivots_checked H Axial.source156 noLinear156 cube156,
   fourth b pivots_checked H Axial.source156 noLinear156 (ends_only 13) xTest156 tTest156⟩

theorem shared_rows (i : Fin 21) (hi : Axial.core i) : Entry (extend H) i := by
  apply Collision.entry b H i hi
  intro d
  rcases hi with rfl | rfl | rfl | rfl
  · exact first_shared b H
  · change false = true at d
    contradiction
  · exact last_shared b H
  · change false = true at d
    contradiction

theorem initial_rows (i : Fin 21) (hi : ¬ needed i) : Entry (extend H) i := by
  by_cases h : Axial.core i
  · exact shared_rows b H i h
  · exact additional_entries b H i (by by_contra e; exact hi ⟨h,e⟩)

end
end Ericksen.AppendixJ.ArcJet
