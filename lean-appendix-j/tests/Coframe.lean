import AppendixJ.MetricRescaling
import AppendixJ.ScaleFamily

open Ericksen.AppendixJ Matrix

/-- Dividing by the middle entry leaves the order of the two other
entries untouched, even in the decreasing convention. -/
example (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) :
    SpatialFlat x F ![4,1,1/4] ↔ SpatialFlat x F ![8,2,1/2] := by
  convert spatialFlat_normalize x F (![8,2,1/2] : Fin 3 → ℂ) (by norm_num) using 1
  norm_num [Matrix.cons_val_two]

/-- On a zero-dimensional base the augmented rank is one, independently
of the vertical coefficients. -/
example (h : Fin 3 → ℂ) : (augmentedRows (0 : Matrix (Fin 0) (Fin 3) ℂ) h).rank = 1 := by
  rw [augmented_rank,rank_zero]

/-- The compensating Euler coefficient has the opposite sign. -/
example : (![1,0,0] : Fin 3 → ℂ) ∈
    LinearMap.ker (0 : Matrix (Fin 1) (Fin 3) ℂ).mulVecLin ∧
    (fun i : Option (Fin 3) => match i with | none => -2 | some j => ![1,0,0] j) ∈
      LinearMap.ker (augmentedRows (0 : Matrix (Fin 1) (Fin 3) ℂ) ![2,3,5]).mulVecLin := by
  rw [augmented_kernel_test]
  simp [LinearMap.mem_ker,dotProduct,Fin.sum_univ_three]

/-- A coordinate basis has a nonvanishing determinant at the closed point. -/
example : ScalePivot (⊤ : Subring ℂ) ((1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  constructor <;> simp
