import AppendixJ.ThirdAngles
import AppendixJ.RankLossDomains

namespace Ericksen.AppendixJ.Third
open Polynomial Angle
noncomputable section
set_option maxHeartbeats 2400000

/-- After separating the two possible rank losses, these are the
factors still relevant to the ordinary moving section. -/
def ordinaryPart (s u : ℂ) :=
  Angle.cross s u * D s u * J s u * L s u * E4 s u * E3 s u * alt s u

def ordinaryValues (s u : ℂ) : Finset ℂ := by
  classical
  exact (ordinaryPart s u).roots.toFinset

def rankValue (s u : ℂ) := (s-u)/(s*(u-1))

variable {s u b : ℂ} (spec : Simple s u)

theorem product (s u : ℂ) :
    remaining s u = gp s u * gm s u * ordinaryPart s u := by
  simp only [remaining,ordinaryPart,exceptional,reduced,common,mul_assoc]

include spec

theorem ordinary_ne : ordinaryPart s u ≠ 0 := by
  have h := remaining_ne spec
  rw [product] at h
  exact (mul_ne_zero_iff.mp h).2

theorem ordinary_degree : (ordinaryPart s u).natDegree = 18 := by
  have h := degree spec
  obtain ⟨p,m,_⟩ := spec.shapes
  rw [product,natDegree_mul (p.mul m).nz (ordinary_ne spec),(p.mul m).degree] at h
  omega

theorem ordinary_count : (ordinaryValues s u).card ≤ 18 := by
  classical
  rw [← ordinary_degree spec]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem ordinary_member : b ∈ ordinaryValues s u ↔ (ordinaryPart s u).eval b = 0 := by
  classical
  simp [ordinaryValues,mem_roots (ordinary_ne spec),IsRoot.def]

theorem plus_iff : s*(u-1)*b + (s-u) = 0 ↔ b = -rankValue s u := by
  rw [rankValue,← neg_div,eq_div_iff spec.pne]
  constructor
  · intro e; linear_combination e
  · intro e; linear_combination e

theorem minus_iff : s*(u-1)*b - (s-u) = 0 ↔ b = rankValue s u := by
  rw [rankValue,eq_div_iff spec.pne,mul_comm b,sub_eq_zero]

theorem rank_ne : rankValue s u ≠ 0 := div_ne_zero (sub_ne_zero.mpr spec.su) spec.pne

theorem split_list : b ∈ candidates s u ↔
    b = -rankValue s u ∨ b = rankValue s u ∨ b ∈ ordinaryValues s u := by
  rw [member spec,product,ordinary_member spec,← plus_iff spec,← minus_iff spec]
  simp only [eval_mul,mul_eq_zero,gp,gm,eval_step,eval_C,or_assoc,sub_eq_add_neg]

theorem progression_value (h : s = u^2) : rankValue s u = 1/u := by
  rw [rankValue,div_eq_div_iff spec.pne spec.u0,h]
  ring

theorem plus_progression (h : s = u^2) (loss : s*(u-1)*b + (s-u) = 0) :
    u*b = -1 ∧ s*b^2 = 1 := by
  rw [(plus_iff spec).mp loss,progression_value spec h,h]
  constructor <;> field_simp [spec.u0]

theorem minus_progression (h : s = u^2) (loss : s*(u-1)*b - (s-u) = 0) :
    u*b = 1 ∧ s*b^2 = 1 := by
  rw [(minus_iff spec).mp loss,progression_value spec h,h]
  constructor <;> field_simp [spec.u0]

end
end Ericksen.AppendixJ.Third
