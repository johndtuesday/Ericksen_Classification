import AppendixJ.PlusSquares

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

def forms : Fin 6 → Poly 7 := ![X 5,X 1,W,X 4,X 3,X 0]

theorem forms_eq (j : Fin 6) : positive.readings j = bind₁ six (forms j) := by
  fin_cases j <;> simp [forms,W,positive,plusReadings,sequence,six]

theorem last_in {I : Ideal (Poly 7)} (f : X 5 ∈ I) (y : X 1 ∈ I)
    (w : W ∈ I) (v : X 4 ∈ I) (t : X 6 ∈ I) : lastIdeal ≤ I := by
  have h : X 2 ∈ I := by simpa [W] using I.sub_mem w v
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl|rfl|rfl)
  exacts [f,y,v,h,t]

variable {s u : ℝ} {a : ℂ}
    (c : Domain s u a) (loss : r s u a = -1) (off : (s:ℂ) ≠ (u:ℂ)^2)
include c loss off

theorem six_squares :
    PowerWitness ((bind₁ six) '' jets s u a) positive.readings positive.powers := by
  intro j
  let H := Ideal.span ((bind₁ six) '' jets s u a ∪ positive.readings '' {i | i < j})
  let I := Ideal.comap (bind₁ six) H
  have inc : jets s u a ⊆ I := fun f hf =>
    show bind₁ six f ∈ H from Ideal.subset_span (Or.inl ⟨f,hf,rfl⟩)
  have x : X 6 ∈ I := by
    change bind₁ six (X 6) ∈ H
    rw [bind₁_X_right]
    exact H.zero_mem
  have old (i : Fin 6) (lt : i < j) : forms i ∈ I :=
    show bind₁ six (forms i) ∈ H from
      Ideal.subset_span (Or.inr ⟨i,lt,forms_eq i⟩)
  rw [forms_eq,← map_pow]
  change forms j ^ 2 ∈ I
  fin_cases j
  · exact first_square c loss inc
  · exact (middle_squares c loss inc (old 0 (by decide))).1
  · exact (middle_squares c loss inc (old 0 (by decide))).2.1
  · exact fourth_square c loss inc (old 0 (by decide)) (old 1 (by decide)) x
  · exact ninth_square c loss inc (last_in (old 0 (by decide)) (old 1 (by decide))
      (old 2 (by decide)) (old 3 (by decide)) x)
  · exact end_square c loss inc off (last_in (old 0 (by decide)) (old 1 (by decide))
      (old 2 (by decide)) (old 3 (by decide)) x) (old 4 (by decide))

/-- J.7.3, G₊ outside the collision. Both cuts and all six readings
are those of plusSection, with the order of the deductions specified above. -/
theorem relative : Relative s u a positive := by
  refine ⟨solved_seven c loss,(bind₁ six) '' jets s u a,six_squares c loss off,?_⟩
  rintro _ ⟨q,⟨hom,_,h⟩,rfl⟩
  refine ⟨quad_six hom,?_⟩
  rw [bind₁_bind₁]
  exact h

end
end Ericksen.AppendixJ.Plus
