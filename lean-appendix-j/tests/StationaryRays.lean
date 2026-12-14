import AppendixJ.RayConverse

open Ericksen.AppendixJ

/-- At the unmixed endpoint the spatial matrix still has rank one. -/
example (m : Fin 3) :
    (rayMatrix (cylinderState m 1 0) (cylinderRates m 1 0)).rank = 1 := by
  obtain ⟨nx,nk⟩ := cylinder_nonvertex (a := 1) (b := 0) m (.inl one_ne_zero)
  exact (ray_matrix_rank nx nk).1

/-- Both a null planar direction and its conjugate are included. -/
example (a : ℂ) (ha : a^2 = -1) :
    1 + a^2 = 0 ∧ StationarySystem (1/4) 4 (cylinderState 2 a 1) (cylinderRates 2 a 1) := by
  refine ⟨by rw [ha]; ring,?_⟩
  exact ((stationary_cylinder_iff (s := 1/4) (u := 4) (by constructor <;> norm_num) _ _).mpr
    ⟨2,a,1,.inr one_ne_zero,rfl,rfl⟩).2.2

/-- In the affine chart on the last axis the derivative slot is −a.
Changing just its sign at a nonzero parameter violates the reading. -/
example (a : ℂ) (na : a ≠ 0) :
    let y := Function.update (cylinderState 2 a 1) 9 a
    ¬ SelectedDerivatives y (rayMatrix y (cylinderRates 2 a 1)) := by
  intro y sel
  have h := (stationary_selected_slots sel _ (ray_matrix_col _ _)).1
  simp [y,cylinder_slots_2,cylinderRates] at h
  exact na (by linear_combination h/2)
