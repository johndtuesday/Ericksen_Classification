import AppendixJ.ScaleComponent

namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K : Type*} [Field K] {m : ℕ}

def augmentedRows (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) :=
  withEuler (spatialRows A h) (scaleEuler m K)

theorem augmented_kernel_test (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K)
    (v : Option (Fin 3) → K) :
    v ∈ ker (augmentedRows A h).mulVecLin ↔
    v ∘ some ∈ ker A.mulVecLin ∧ v none = -(h ⬝ᵥ (v ∘ some)) := by
  rw [mem_ker,mulVecLin_apply,augmentedRows,withEuler_action,mem_ker,mulVecLin_apply]
  constructor
  · intro e
    refine ⟨funext fun i => ?_,?_⟩
    · simpa [scaleEuler,spatialRows,mulVec] using congrFun e (some i)
    · exact eq_neg_of_add_eq_zero_left (by
        simpa [scaleEuler,spatialRows,mulVec] using congrFun e none)
  · rintro ⟨e,hv⟩
    funext i
    cases i with
    | none => simp [scaleEuler,spatialRows,mulVec,hv]
    | some j => simpa [scaleEuler,spatialRows,mulVec] using congrFun e j

/-- Forgetting the Euler coefficient identifies the augmented kernel
with the horizontal one. Its inverse inserts the unique compensating rate. -/
def augmentedKernelEquiv (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) :
    ker (augmentedRows A h).mulVecLin ≃ₗ[K] ker A.mulVecLin where
  toFun v := ⟨v.val ∘ some,((augmented_kernel_test A h _).mp v.property).1⟩
  invFun v := ⟨(fun i => match i with | none => -(h ⬝ᵥ v.val) | some j => v.val j),
    (augmented_kernel_test A h _).mpr ⟨v.property,rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | some j => rfl
    | none => exact ((augmented_kernel_test A h _).mp v.property).2.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem augmented_rank (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) :
    (augmentedRows A h).rank = A.rank + 1 := by
  have a := (augmentedRows A h).mulVecLin.finrank_range_add_finrank_ker
  have b := A.mulVecLin.finrank_range_add_finrank_ker
  rw [(augmentedKernelEquiv A h).finrank_eq] at a
  change (augmentedRows A h).rank + _ = _ at a
  change A.rank + _ = _ at b
  simp only [finrank_pi,Fintype.card_option,Fintype.card_fin] at a b
  omega

theorem equal_chart_ranks {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}
    {L : Matrix (Fin m) (Fin 3) ℂ} {b : Fin 3 → ℂ}
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (generic : RankComparison A h x F) (fiber : RankComparison L b x F) :
    L.rank = A.rank ∧ (spatialRows L b).rank = (spatialRows A h).rank := by
  have e : (augmentedRows L b).rank = (augmentedRows A h).rank :=
    fiber.augmented.symm.trans generic.augmented
  rw [augmented_rank,augmented_rank] at e
  exact ⟨Nat.add_right_cancel e,fiber.spatial.symm.trans generic.spatial⟩

end Ericksen.AppendixJ
