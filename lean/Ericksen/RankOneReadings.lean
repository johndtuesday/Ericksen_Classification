import Ericksen.HomogeneousReadingFibres
namespace Ericksen.OneTwist
noncomputable section
open Set MvPolynomial
open scoped BigOperators

/-- Finitely many sample rows detect vanishing against an arbitrary family
of rows in a finite-dimensional coordinate space. No regularity of the rows. -/
theorem finite_sample_rows {Z α : Type} [Fintype α] (row : Z → α → ℂ) :
    ∃ t : Finset Z, ∀ M : α → ℂ, (∀ z ∈ t, ∑ i, row z i * M i = 0) →
      ∀ z, ∑ i, row z i * M i = 0 := by
  classical
  obtain ⟨b,sub,_,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (range row)
  choose src hs using fun j : b => sub j.property
  refine ⟨Finset.univ.image src, ?_⟩
  intro M hz z
  let L : (α → ℂ) →ₗ[ℂ] ℂ := ∑ i, M i • LinearMap.proj i
  have evalL (v : α → ℂ) : L v = ∑ i, v i * M i := by
    simp [L, LinearMap.sum_apply, mul_comm]
  have incl : Submodule.span ℂ (range row) ≤ LinearMap.ker L := by
    rw [← span]; apply Submodule.span_le.mpr
    intro v hv
    change L v = 0
    have hh : row (src ⟨v,hv⟩) = v := hs _
    rw [evalL, ← hh]
    exact hz _ (Finset.mem_image_of_mem src (Finset.mem_univ _))
  exact (evalL _).symm.trans (incl (Submodule.subset_span (mem_range_self z)))

/-- Vanishing of all rectangular two-by-two minors, written without division.
This permits a rectangular coefficient array with any number of rows and columns. -/
def minorZero {I J : Type} (M : I × J → ℂ) : Prop :=
  ∀ i j k l, M (i,j)*M (k,l) = M (k,j)*M (i,l)

/-- A rank-at-most-one array has a finite fibre for any pointwise linear
measurement whose homogeneous zero fibre has no nonzero rank-one array.
Arbitrarily many evaluations can be prescribed. -/
theorem finite_rank_one_readings {I J Z : Type} [Fintype I] [Fintype J]
    (row : Z → I × J → ℂ)
    (vertex : ∀ M, minorZero M → (∀ z, ∑ p, row z p * M p = 0) → M = 0)
    (value : Z → ℂ) :
    {M | minorZero M ∧ ∀ z, ∑ p, row z p * M p = value z}.Finite := by
  classical
  obtain ⟨t, detect⟩ := finite_sample_rows row
  let e := Fintype.equivFin (I × J)
  let N := Fintype.card (I × J)
  let V (i : I) (j : J) : MvPolynomial (Fin N) ℂ := X (e (i,j))
  let W := fun _ : Fin N => (1 : ℕ)
  let m : ((I × J) × (I × J)) ⊕ (↑t) → MvPolynomial (Fin N) ℂ := Sum.elim
    (fun h => V h.1.1 h.1.2 * V h.2.1 h.2.2 - V h.2.1 h.1.2 * V h.1.1 h.2.2)
    (fun z => ∑ p, row z p • X (e p))
  let d : ((I × J) × (I × J)) ⊕ (↑t) → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  let v : ((I × J) × (I × J)) ⊕ (↑t) → ℂ := Sum.elim (fun _ => 0) (fun z => value z)
  have evalMinor x i j k l : eval x (m (.inl ((i,j),(k,l)))) =
      x (e (i,j))*x (e (k,l))-x (e (k,j))*x (e (i,l)) := by simp [m,V]
  have evalRow x (z : t) : eval x (m (.inr z)) = ∑ p, row z p * x (e p) := by
    change eval x (∑ p, row z p • X (e p)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro p _
    exact (MvPolynomial.smul_eval x (X (e p)) (row z p)).trans
      (congrArg (row z p * ·) (MvPolynomial.eval_X (f := x) (e p)))
  have lin (i : I) (j : J) : IsWeightedHomogeneous W (V i j) 1 :=
    isWeightedHomogeneous_X ℂ W _
  have grade h : IsWeightedHomogeneous W (m h) (d h) := by
    rcases h with ⟨⟨i,j⟩,⟨k,l⟩⟩ | z
    · exact (weightedHomogeneousSubmodule ℂ W 2).sub_mem ((lin i j).mul (lin k l))
        ((lin k j).mul (lin i l))
    · apply (weightedHomogeneousSubmodule ℂ W 1).sum_mem
      intro p _; exact (weightedHomogeneousSubmodule ℂ W 1).smul_mem _ (isWeightedHomogeneous_X ℂ W _)
  have fin := finite_homogeneous_readings m d (by rintro (h | z) <;> norm_num [d]) grade (by
    intro x hx
    have ez := vertex (x ∘ e) (fun i j k l =>
      sub_eq_zero.mp ((evalMinor x i j k l).symm.trans (hx (.inl ((i,j),(k,l))))))
      (detect _ (fun z hz => (evalRow x ⟨z,hz⟩).symm.trans (hx (.inr ⟨z,hz⟩))))
    funext j; simpa using congrFun ez (e.symm j)) v
  apply (fin.image (fun x => x ∘ e)).subset
  rintro M ⟨hm,hr⟩
  refine ⟨M ∘ e.symm, ?_, by funext p; simp⟩
  rintro (⟨⟨i,j⟩,⟨k,l⟩⟩ | z)
  · simp [evalMinor,v,hm i j k l]
  · simpa [evalRow,v] using hr z

end
end Ericksen.OneTwist
