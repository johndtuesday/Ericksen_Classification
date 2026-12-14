import AppendixJ.MinorRank
import AppendixJ.MovingDimension

namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K I : Type*} [Field K] {O : Subring K} {n : ℕ}

/-- A pivot invertible in the local ring. -/
structure ScalePivot (O : Subring K) (B : Matrix (Fin n) (Fin n) K) : Prop where
  entries : ∀ i j, B i j ∈ O
  nz : B.det ≠ 0
  regular : B.det⁻¹ ∈ O

theorem local_det_mem {A : Matrix (Fin n) (Fin n) K} (h : ∀ i j, A i j ∈ O) :
    A.det ∈ O := by
  let C : Matrix (Fin n) (Fin n) O := fun i j => ⟨A i j,h i j⟩
  have e : O.subtype C.det = A.det := O.subtype.map_det C
  exact e ▸ C.det.property

variable {B : Matrix (Fin n) (Fin n) K}

theorem pivot_solve (P : ScalePivot O B) (b : Fin n → K) (reg : ∀ i, b i ∈ O) :
    ∃ c, B *ᵥ c = b ∧ ∀ i, c i ∈ O := by
  refine ⟨B.det⁻¹ • B.cramer b,?_,?_⟩
  · rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ P.nz]
  intro i
  change B.det⁻¹ * B.cramer b i ∈ O
  rw [cramer_apply]
  apply O.mul_mem P.regular
  apply local_det_mem
  intro x y
  by_cases eq : y = i
  · subst y; simpa using reg x
  · simp [Matrix.updateCol_apply,eq,P.entries]

theorem pivot_solution_regular (P : ScalePivot O B) (v : Fin n → K)
    (reg : ∀ i, (B *ᵥ v) i ∈ O) : ∀ i, v i ∈ O := by
  obtain ⟨c,e,h⟩ := pivot_solve P _ reg
  have u : IsUnit B := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr P.nz)
  exact (mulVec_injective_of_isUnit u e : c = v) ▸ h

theorem pivot_dual (P : ScalePivot O B) : ScalePivot O Bᵀ :=
  ⟨fun i j => P.entries j i,by rw [det_transpose]; exact P.nz,
    by rw [det_transpose]; exact P.regular⟩

/-- Restriction to a pivot of full rank leaves the kernel unchanged. -/
theorem pivot_detects_kernel [Fintype I] (A : Matrix I (Fin 3) K)
    (r : Fin n → I) (c : Fin n → Fin 3)
    (bound : A.rank ≤ n) (nz : (A.submatrix r c).det ≠ 0)
    (v : Fin 3 → K) (zero : ∀ i, (A *ᵥ v) (r i) = 0) : A *ᵥ v = 0 := by
  let T := A.submatrix r id
  have d : n ≤ T.rank := rank_ge_of_minor T _root_.id c nz
  have inc : ker A.mulVecLin ≤ ker T.mulVecLin := by
    intro x hx
    exact mem_ker.mpr (funext fun i => congrFun (mem_ker.mp hx) (r i))
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := T.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at a
  change T.rank + _ = _ at b
  have e := Submodule.eq_of_le_of_finrank_le inc (by omega)
  suffices v ∈ ker A.mulVecLin from mem_ker.mp this
  rw [e]
  exact mem_ker.mpr (funext zero)

end Ericksen.AppendixJ
