import AppendixJ.ScaleFiberRank

namespace Ericksen.AppendixJ
open Matrix

variable {K I : Type*} [Field K] {O : Subring K} {n : ℕ}

/-- The local property used when a minor survives in the residue field. -/
def DetectsUnits (ρ : O →+* ℂ) : Prop := ∀ a : O, ρ a ≠ 0 → IsUnit a

theorem pivot_of_residue {ρ : O →+* ℂ} (units : DetectsUnits ρ)
    (T : Matrix (Fin n) (Fin n) O) (det : (T.map ρ).det ≠ 0) :
    ScalePivot O (T.map O.subtype) := by
  have nz : ρ T.det ≠ 0 := by rw [ρ.map_det]; exact det
  have inv := units T.det nz
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp inv
  have e : (T.map O.subtype).det * (y : K) = 1 := by
    simpa only [map_mul,map_one,O.subtype.map_det] using congrArg O.subtype hy
  exact ⟨fun i j => (T i j).property,left_ne_zero_of_mul_eq_one e,
    (inv_eq_of_mul_eq_one_right e).symm ▸ y.property⟩

variable [Fintype I]

/-- A full-rank minor on the closed fiber gives a pivot over the local
ring, including the empty determinant at rank zero. -/
theorem pivot_of_fiber_rank {ρ : O →+* ℂ} (units : DetectsUnits ρ)
    (T : Matrix I (Fin 3) O) (rank : (T.map ρ).rank = n) :
    ∃ (r : Fin n → I) (c : Fin n → Fin 3),
      ScalePivot O ((T.map O.subtype).submatrix r c) := by
  subst n
  obtain ⟨r,c,d⟩ := exists_rank_minor (T.map ρ)
  exact ⟨r,c,pivot_of_residue units (T.submatrix r c) d⟩

/-- At rank three keep the order of all three columns. -/
theorem full_pivot_of_fiber_rank {ρ : O →+* ℂ} (units : DetectsUnits ρ)
    (T : Matrix I (Fin 3) O) (rank : (T.map ρ).rank = 3) :
    ∃ r : Fin 3 → I, ScalePivot O ((T.map O.subtype).submatrix r id) := by
  obtain ⟨r,h⟩ := select_rank_rows (T.map ρ)
  let e := finCongr rank.symm
  have li : LinearIndependent ℂ (((T.map ρ).submatrix (r ∘ e) id).row) :=
    h.comp e e.injective
  exact ⟨r ∘ e,pivot_of_residue units (T.submatrix (r ∘ e) id)
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
      (linearIndependent_rows_iff_isUnit.mp li)))⟩

end Ericksen.AppendixJ
