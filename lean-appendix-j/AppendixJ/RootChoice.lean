import AppendixJ.SignedFrame
import AppendixJ.CenterReversal

namespace Ericksen.AppendixJ
set_option maxHeartbeats 2000000
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
  {s u x y v w : ℂ}

theorem LabelFrame.signed_center (a : Bool) (h : F.center x y) :
    (F.signed a).center (if a then -x else x) (if a then y else -y) := by
  obtain ⟨c,χ,hb,hd⟩ := h
  have z (i f) : χ (F.D i f) = 0 := by simp [hd]
  refine ⟨c,χ,?_,?_⟩
  · intro j
    cases a <;> fin_cases j <;> dsimp [signed,signNine] <;>
      simp [hb,centerHead]
  · intro i f
    cases a <;> fin_cases i <;> simp [signed,signAxes,z]

/-- Match either prescribed square root independently. All changes
are made on the component before evaluating the minor. -/
theorem LabelFrame.choose_roots (full : F.full) (h : F.center x y)
    (hu : u ≠ 1) (hxy : jointNullCenter s u ![1,x,y])
    (hvw : jointNullCenter s u ![1,v,w]) :
    ∃ G : LabelFrame A, G.d = F.d ∧ G.full ∧ G.center v w := by
  have ratio : s - 1 = ((s-1)/(u-1))*(u-1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hu)).symm
  obtain ⟨a,b⟩ := (normalized_center_iff hu ratio _ _).mp hxy
  obtain ⟨c,d⟩ := (normalized_center_iff hu ratio _ _).mp hvw
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (c.trans a.symm) with rfl|rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (d.trans b.symm) with rfl|rfl
  · exact ⟨F,rfl,full,h⟩
  · exact ⟨F.signed false,rfl,F.signed_full false full,F.signed_center false h⟩
  · exact ⟨F.signed true,rfl,F.signed_full true full,F.signed_center true h⟩
  · exact ⟨(F.signed true).signed false,rfl,(F.signed true).signed_full false (F.signed_full true full),
      (F.signed true).signed_center false (F.signed_center true h)⟩

end Ericksen.AppendixJ
