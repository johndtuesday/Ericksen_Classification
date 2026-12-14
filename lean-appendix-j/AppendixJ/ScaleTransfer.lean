import AppendixJ.ScaleTrace

namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K I X : Type*} [Field K] {m : ℕ}

/-- The same index order as the augmented field of the component. -/
def withEuler (F : Matrix I (Fin 3) K) (e : I → K) : Matrix I (Option (Fin 3)) K :=
  fun i j => match j with
    | none => e i
    | some k => F i k

theorem withEuler_action (F : Matrix I (Fin 3) K) (e : I → K)
    (v : Option (Fin 3) → K) :
    withEuler F e *ᵥ v = v none • e + F *ᵥ (v ∘ some) := by
  funext i
  simp only [mulVec,dotProduct,Fintype.sum_option,withEuler,Pi.add_apply,Function.comp_apply,
    Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (e i)]

theorem withEuler_inclusion (F : Matrix I (Fin 3) K) (e : I → K) :
    range F.mulVecLin ≤ range (withEuler F e).mulVecLin := by
  rintro _ ⟨v,rfl⟩
  let w : Option (Fin 3) → K := fun i => match i with | none => 0 | some j => v j
  refine ⟨w,?_⟩
  rw [mulVecLin_apply,withEuler_action]
  change (0 : K) • e + F *ᵥ v = F *ᵥ v
  rw [zero_smul,zero_add]

theorem euler_rank_test (F : Matrix I (Fin 3) K) (e : I → K) :
    e ∈ range F.mulVecLin ↔ (withEuler F e).rank = F.rank := by
  have le := withEuler_inclusion F e
  constructor
  · intro mem
    have eq : range (withEuler F e).mulVecLin = range F.mulVecLin := by
      apply le_antisymm _ le
      rintro _ ⟨v,rfl⟩
      rw [mulVecLin_apply,withEuler_action]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ mem) ⟨v ∘ some,rfl⟩
    exact congrArg (fun W : Submodule K (I → K) => finrank K W) eq
  · intro eq
    rw [Submodule.eq_of_le_of_finrank_le le eq.le]
    exact ⟨Pi.single none 1,by rw [mulVecLin_apply,mulVec_single_one]; rfl⟩

def scaleEuler (m : ℕ) (K : Type*) [Field K] : Option (Fin m) → K
  | none => 1
  | some _ => 0

theorem spatial_rows_lift {A : Matrix (Fin m) (Fin 3) K} {h p : Fin 3 → K}
    (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1) :
    scaleEuler m K ∈ range (spatialRows A h).mulVecLin := by
  refine ⟨p,?_⟩
  funext i
  cases i with
  | none => exact ver
  | some i => exact congrFun hor i

/-- Only the two rank comparisons pass from the generic tangent chart
to a closed seventeen-coordinate point. The coefficient fields can differ. -/
structure RankComparison (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K)
    (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) : Prop where
  spatial : F.rank = (spatialRows A h).rank
  augmented : (withEuler F (jetEuler x)).rank =
    (withEuler (spatialRows A h) (scaleEuler m K)).rank

theorem scale_at_state {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
    {h : Fin 3 → K} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (T : ScaleTrace S) (rk : ScaleRanks S A h) (cmp : RankComparison A h x F)
    (pos : 0 < F.rank) :
    F.rank ≤ 2 ∧ jetEuler x ∈ range F.mulVecLin := by
  obtain ⟨lo,p,_,hp,ep,_⟩ := scale_two_generators (scale_top_of_trace T) rk
    (cmp.spatial ▸ pos)
  refine ⟨cmp.spatial.le.trans lo,(euler_rank_test _ _).mpr ?_⟩
  rw [cmp.augmented,cmp.spatial]
  exact (euler_rank_test _ _).mp (spatial_rows_lift hp ep)

end Ericksen.AppendixJ
