import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Matrix Finset
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable {ι : Type*} [DecidableEq ι]

/-- The Leibniz rule replaces one factor at a time, including at a zero factor. -/
theorem derive_product (D : Derivation K R R) (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, Function.update f i (D (f i)) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,D.leibniz,ih,Finset.sum_insert ha,Finset.prod_insert ha,
      Function.update_self,Finset.prod_congr rfl (fun j hj => Function.update_of_ne
        (ne_of_mem_of_not_mem hj ha) _ _),smul_eq_mul,smul_eq_mul,Finset.mul_sum,add_comm]
    congr 1
    · exact mul_comm _ _
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.prod_insert ha,Function.update_of_ne (ne_of_mem_of_not_mem hi ha).symm]

variable [Fintype ι]

/-- Differentiate the determinant by replacing each column in turn. -/
theorem derive_det_columns (D : Derivation K R R) (A : Matrix ι ι R) :
    D A.det = ∑ j, (A.updateCol j (fun i => D (A i j))).det := by
  simp only [det_apply,map_sum,Units.smul_def,map_zsmul,derive_product,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : i = j
  · subst i; simp
  · simp [Function.update_of_ne e,Matrix.updateCol_ne,e]

/-- The same formula in rows. -/
theorem derive_det_rows (D : Derivation K R R) (A : Matrix ι ι R) :
    D A.det = ∑ i, (A.updateRow i (fun j => D (A i j))).det := by
  rw [← A.det_transpose,derive_det_columns]
  apply Finset.sum_congr rfl
  intro i _
  rw [← det_transpose,Matrix.updateCol_transpose]
  rfl

end Ericksen.AppendixJ
