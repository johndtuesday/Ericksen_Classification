import AppendixJ.MinorTransport
import Mathlib.Algebra.Polynomial.Derivation

namespace Ericksen.AppendixJ
open Matrix Finset Polynomial
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First variation of a determinant, with one changed row or one changed
column. Applying the polynomial derivative to A + tB gives both formulas. -/
theorem det_variation_rows_columns (A B : Matrix n n R) :
    (∑ i, (A.updateRow i (B i)).det) = ∑ j, (A.updateCol j (fun i => B i j)).det := by
  let P : Matrix n n R[X] := fun i j => C (A i j) + X * C (B i j)
  have eq := (derive_det_rows (derivative' (R := R)) P).symm.trans
    (derive_det_columns (derivative' (R := R)) P)
  apply_fun evalRingHom (0 : R) at eq
  simp only [map_sum,RingHom.map_det] at eq
  convert eq using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> congr 1 <;> ext j k
  · by_cases e : j = i <;> simp [P,updateRow_apply,e,derivative',Matrix.map_apply]
  · by_cases e : k = i <;> simp [P,updateCol_apply,e,derivative',Matrix.map_apply]

variable {m l : Type*}

/-- The ideal of all minors of a given size. Repeated rows and columns are
allowed in the selections and contribute zero. -/
def minorIdeal (A : Matrix m l R) (k : ℕ) : Ideal R :=
  Ideal.span {p | ∃ (r : Fin k → m) (c : Fin k → l), p = (A.submatrix r c).det}

theorem selected_minor_mem (A : Matrix m l R) {k : ℕ} (r : Fin k → m) (c : Fin k → l) :
    (A.submatrix r c).det ∈ minorIdeal A k := Ideal.subset_span ⟨r,c,rfl⟩

private theorem det_updateRow_combo (A : Matrix n n R) (j : n) {s : Type*} [Fintype s]
    (u : s → n → R) (v : s → R) :
    (A.updateRow j (∑ i, v i • u i)).det = ∑ i, v i * (A.updateRow j (u i)).det := by
  classical
  generalize h : (Finset.univ : Finset s) = S
  clear h
  induction S using Finset.induction_on with
  | empty => simpa using (det_updateRow_smul A j (0 : R) (0 : n → R))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi,det_updateRow_add,det_updateRow_smul]
    rw [ih]

private theorem det_updateCol_combo (A : Matrix n n R) (j : n) {s : Type*} [Fintype s]
    (u : s → n → R) (v : s → R) :
    (A.updateCol j (∑ i, v i • u i)).det = ∑ i, v i * (A.updateCol j (u i)).det := by
  have eq (z : n → R) : (A.updateCol j z).det = (A.transpose.updateRow j z).det := by
    rw [← det_transpose,updateRow_transpose]
  simpa only [eq] using det_updateRow_combo A.transpose j u v

/-- Transport on the two indices preserves every minor ideal, without
inverting a pivot or assuming a smooth point. -/
theorem minor_ideal_stable [Fintype m] [Fintype l] (D : Derivation K R R) (A : Matrix m l R)
    (L : Matrix m m R) (B : Matrix l l R)
    (motion : ∀ i j, D (A i j) = (L * A) i j + (A * B) i j)
    (k : ℕ) {p : R} (hp : p ∈ minorIdeal A k) : D p ∈ minorIdeal A k := by
  classical
  induction hp using Submodule.span_induction with
  | mem p mem =>
    obtain ⟨r,c,rfl⟩ := mem
    rw [derive_det_columns]
    have split (j : Fin k) : (fun i => D (A.submatrix r c i j)) =
        (fun i => (L*A) (r i) (c j)) + (fun i => (A*B) (r i) (c j)) :=
      funext fun i => motion (r i) (c j)
    simp only [split,det_updateCol_add,Finset.sum_add_distrib]
    apply Ideal.add_mem
    · change (∑ j, ((A.submatrix r c).updateCol j (fun i => (L*A).submatrix r c i j)).det) ∈ _
      rw [← det_variation_rows_columns (A.submatrix r c) ((L*A).submatrix r c)]
      apply Ideal.sum_mem
      intro i _
      have row : ((L*A).submatrix r c) i = ∑ u, L (r i) u • (fun j => A u (c j)) := by
        funext j; simp [mul_apply]
      rw [row,det_updateRow_combo]
      apply Ideal.sum_mem; intro u _
      apply Ideal.mul_mem_left
      convert selected_minor_mem A (Function.update r i u) c using 2
      ext h j; by_cases e : h = i <;> simp [updateRow_apply,e,Function.update,submatrix]
    · apply Ideal.sum_mem; intro j _
      have col : (fun i => (A*B) (r i) (c j)) = ∑ v, B v (c j) • (fun i => A (r i) v) := by
        funext i; simp [mul_apply,mul_comm]
      rw [col,det_updateCol_combo]
      apply Ideal.sum_mem; intro v _
      apply Ideal.mul_mem_left
      convert selected_minor_mem A r (Function.update c j v) using 2
      ext i h; by_cases e : h = j <;> simp [updateCol_apply,e,Function.update,submatrix]
  | zero => simp
  | add _ _ _ _ hp hq => simpa using (minorIdeal A k).add_mem hp hq
  | smul a b hb ih =>
    change D (a*b) ∈ _
    rw [D.leibniz]
    exact (minorIdeal A k).add_mem ((minorIdeal A k).mul_mem_left a ih) ((minorIdeal A k).mul_mem_right _ hb)

end Ericksen.AppendixJ
