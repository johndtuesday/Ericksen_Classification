import AppendixJ.ScalePivot

namespace Ericksen.AppendixJ
open Matrix
variable {K I : Type*} [Field K] {O : Subring K} {n : ℕ}

def insertSlots [DecidableEq I] (s : Fin n → I) (z : Fin n → K) : I → K :=
  ∑ i, z i • (Pi.single (s i) 1 : I → K)

theorem insert_regular [Fintype I] [DecidableEq I] (r : Fin n → I) (z : Fin n → K)
    (reg : ∀ i, z i ∈ O) (j : I) : insertSlots r z j ∈ O := by
  rw [insertSlots,Finset.sum_apply]
  apply O.sum_mem
  intro i _
  by_cases e : j = r i
  · simp [e,reg]
  · simp [Pi.single_apply,e,O.zero_mem]

theorem insert_dot [Fintype I] [DecidableEq I] (s : Fin n → I) (z : Fin n → K)
    (w : I → K) : insertSlots s z ⬝ᵥ w = z ⬝ᵥ (w ∘ s) := by
  unfold insertSlots dotProduct
  simp only [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

/-- A vertical row annihilating the kernel of a projection factors
through it by a regular covector on every full-rank pivot chart. -/
theorem regular_partial_connection [Fintype I] [DecidableEq I]
    (A : Matrix I (Fin 3) K) (h : Fin 3 → K) (reg : ∀ i, h i ∈ O)
    (r : Fin n → I) (c : Fin n → Fin 3)
    (bound : A.rank ≤ n) (P : ScalePivot O (A.submatrix r c))
    (vanish : ∀ v, A *ᵥ v = 0 → h ⬝ᵥ v = 0) :
    ∃ b : I → K, (∀ i, b i ∈ O) ∧ ∀ v, b ⬝ᵥ (A *ᵥ v) = h ⬝ᵥ v := by
  obtain ⟨t,et,rt⟩ := pivot_solve (pivot_dual P) (h ∘ c) (fun i => reg _)
  rw [mulVec_transpose] at et
  refine ⟨insertSlots r t,insert_regular r t rt,?_⟩
  intro v
  obtain ⟨z,ez⟩ : ∃ z, A.submatrix r c *ᵥ z = (A *ᵥ v) ∘ r := by
    refine ⟨(A.submatrix r c).det⁻¹ • (A.submatrix r c).cramer ((A *ᵥ v) ∘ r),?_⟩
    rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ P.nz]
  have diff : A *ᵥ (v - insertSlots c z) = 0 := by
    apply pivot_detects_kernel A r c bound P.nz
    intro i
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
    change _ = (fun j => A (r i) j) ⬝ᵥ insertSlots c z
    rw [dotProduct_comm,insert_dot,dotProduct_comm]
    exact (congrFun ez i).symm
  have w := vanish _ diff
  rw [dotProduct_sub,sub_eq_zero,dotProduct_comm (h) (insertSlots _ _),insert_dot] at w
  rw [insert_dot,← ez,dotProduct_mulVec,et,w,dotProduct_comm]

end Ericksen.AppendixJ
