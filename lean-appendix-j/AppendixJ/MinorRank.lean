import AppendixJ.DeterminantalIdeal
import Mathlib.Data.Matrix.Rank

namespace Ericksen.AppendixJ
open Matrix Module
variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- Choose actual coordinate rows forming a basis of the row space. -/
theorem select_rank_rows (A : Matrix m n K) :
    ∃ r : Fin A.rank → m, LinearIndependent K (A.row ∘ r) := by
  classical
  obtain ⟨t,r,inj,span,ind⟩ := exists_linearIndependent' K A.row
  haveI := Finite.of_injective r inj
  letI := Fintype.ofFinite t
  have card : Fintype.card t = A.rank := by
    rw [A.rank_eq_finrank_span_row,← span,finrank_span_eq_card ind]
  let e := (Fintype.equivFinOfCardEq card).symm
  exact ⟨r ∘ e,ind.comp e e.injective⟩

/-- Some square submatrix of order equal to the rank has nonzero
determinant. This includes the empty minor at rank zero. -/
theorem exists_rank_minor (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨r,hr⟩ := select_rank_rows A
  let M := A.submatrix r id
  have rankM : M.transpose.rank = A.rank := by
    rw [rank_transpose]
    have h : LinearIndependent K M.row := hr
    simpa using h.rank_matrix
  obtain ⟨c,hc⟩ := select_rank_rows M.transpose
  let e := finCongr rankM.symm
  refine ⟨r,c ∘ e,?_⟩
  have li : LinearIndependent K (A.submatrix r (c ∘ e)).col := hc.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp li))

/-- Every nonvanishing minor witnesses a lower bound for the numerical rank. -/
theorem rank_ge_of_minor (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (c : Fin k → n)
    (nz : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  classical
  have li := Matrix.linearIndependent_cols_of_det_ne_zero nz
  let project : (m → K) →ₗ[K] (Fin k → K) := LinearMap.funLeft K K r
  have before : LinearIndependent K (A.col ∘ c) := LinearIndependent.of_comp project li
  have incl : Set.range (A.col ∘ c) ⊆ Set.range A.col :=
    fun _ ⟨i,h⟩ => ⟨c i,h⟩
  have dim := Submodule.finrank_mono (Submodule.span_mono (R := K) incl)
  simpa [finrank_span_eq_card before,rank_eq_finrank_span_cols] using dim

/-- Two matrices have equal rank if all their minor orders have the same
vanishing tests. Individual minors may vary, even on the same family. -/
theorem rank_eq_of_minor_orders (A B : Matrix m n K)
    (vanish : ∀ k : ℕ, (∀ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det = 0) ↔
      ∀ (r : Fin k → m) (c : Fin k → n), (B.submatrix r c).det = 0) : A.rank = B.rank := by
  have transfer (M N : Matrix m n K)
      (test : ∀ k : ℕ, (∀ (r : Fin k → m) (c : Fin k → n), (N.submatrix r c).det = 0) →
        ∀ (r : Fin k → m) (c : Fin k → n), (M.submatrix r c).det = 0) : M.rank ≤ N.rank := by
    obtain ⟨r,c,nz⟩ := exists_rank_minor M
    by_contra! less
    apply nz (test _ (fun u v => by
      by_contra nonzero
      exact (not_le_of_gt less) (rank_ge_of_minor N u v nonzero)) r c)
  exact le_antisymm (transfer A B (fun k => (vanish k).2)) (transfer B A (fun k => (vanish k).1))

end Ericksen.AppendixJ
