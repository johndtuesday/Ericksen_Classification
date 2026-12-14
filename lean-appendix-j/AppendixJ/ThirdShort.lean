import AppendixJ.ThirdAxes
import AppendixJ.ThirdMoving

namespace Ericksen.AppendixJ.Third
open Polynomial Angle
noncomputable section
set_option maxHeartbeats 2800000

/-- In a generating frame we can drop the extra pivot from the
ordinary relative calculation as well as from the fixed-angle bound. -/
def framedPart (s u : ℂ) :=
  Angle.cross s u * D s u * J s u * L s u * E4 s u * E3 s u

def framedValues (s u : ℂ) : Finset ℂ := by
  classical
  exact (framedPart s u).roots.toFinset

theorem common_product (s u : ℂ) :
    exceptional s u = gp s u * gm s u * framedPart s u := by
  simp only [framedPart,exceptional,reduced,common,mul_assoc]

variable {s u b : ℂ} (spec : Simple s u)
include spec

theorem framed_ne : framedPart s u ≠ 0 := by
  have h := spec.exceptional_ne
  rw [common_product] at h
  exact (mul_ne_zero_iff.mp h).2

theorem framed_degree : (framedPart s u).natDegree = 16 := by
  have h := spec.degrees.2.2.2
  obtain ⟨p,m,_⟩ := spec.shapes
  rw [common_product,natDegree_mul (p.mul m).nz (framed_ne spec),(p.mul m).degree] at h
  omega

theorem framed_count : (framedValues s u).card ≤ 16 := by
  classical
  rw [← framed_degree spec]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem framed_member : b ∈ framedValues s u ↔ (framedPart s u).eval b = 0 := by
  classical
  simp [framedValues,mem_roots (framed_ne spec),IsRoot.def]

theorem split_common : (exceptional s u).eval b = 0 ↔
    b = -rankValue s u ∨ b = rankValue s u ∨ b ∈ framedValues s u := by
  rw [common_product,framed_member spec,← plus_iff spec,← minus_iff spec]
  simp only [eval_mul,mul_eq_zero,gp,gm,eval_step,eval_C,or_assoc,sub_eq_add_neg]

theorem framed_subset : framedValues s u ⊆ ordinaryValues s u := by
  intro v h
  rw [ordinary_member spec,ordinaryPart,eval_mul]
  exact mul_eq_zero.mpr (Or.inl ((framed_member spec).mp h))

end
end Ericksen.AppendixJ.Third
