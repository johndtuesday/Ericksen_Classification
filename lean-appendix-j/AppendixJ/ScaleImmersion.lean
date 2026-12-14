import AppendixJ.ScaleSpecialization

namespace Ericksen.AppendixJ
open Matrix MvPolynomial LinearMap
variable {K M N V : Type*} [Field K] [Fintype M] [Fintype N]

theorem immersion_rank (J : Matrix V M K) (inj : Function.Injective J.mulVec)
    (B : Matrix M N K) : (J * B).rank = B.rank := by
  have eq : ker (J*B).mulVecLin = ker B.mulVecLin := by
    ext z
    rw [mem_ker,mem_ker,mulVecLin_apply,mulVecLin_apply,← mulVec_mulVec]
    exact ⟨fun e => inj (e.trans (mulVec_zero J).symm),fun e => by rw [e,mulVec_zero]⟩
  have a := (J*B).mulVecLin.finrank_range_add_finrank_ker
  rw [eq] at a
  exact Nat.add_right_cancel (a.trans B.mulVecLin.finrank_range_add_finrank_ker.symm)

local notation "P" => MvPolynomial (Fin 17) ℂ

noncomputable def eulerRows (i : Fin 17) : P := C (cylinderWeight i : ℂ) * X i

theorem withEuler_evaluation (B : Matrix (Fin 17) (Fin 3) P) (x : Fin 17 → ℂ) :
    (withEuler B eulerRows).map (eval x) = withEuler (B.map (eval x)) (jetEuler x) := by
  ext i j
  cases j
  · simp [withEuler,eulerRows,jetEuler]
  · rfl

/-- Inputs to the passage from a closed state to a rational chart.
The differential of the immersion has one scale column and m tangent
columns. The rational state may be normalized by a nonzero bracket. -/
structure ChartImmersion (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P)
    (φ : P →+* K) {m : ℕ} (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) where
  hit : Z ≤ RingHom.ker φ
  nonvertex : ∃ i, φ (X i) ≠ 0
  J : Matrix (Fin 17) (Option (Fin m)) K
  injective : Function.Injective J.mulVec
  spatial : B.map φ = J * spatialRows A h
  scale : (fun i => φ (eulerRows i)) = J *ᵥ scaleEuler m K

variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
variable {φ : P →+* K} {m : ℕ} {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}

theorem immersion_augmented (G : ChartImmersion Z B φ A h) :
    (withEuler B eulerRows).map φ = G.J * withEuler (spatialRows A h) (scaleEuler m K) := by
  ext i j
  cases j with
  | none => exact congrFun G.scale i
  | some j => exact congrArg (fun W : Matrix (Fin 17) (Fin 3) K => W i j) G.spatial

/-- Closed-point rank constancy suffices. No separate generic rank
comparison or lifting of a closed-point minor is needed. -/
theorem rank_comparison_of_immersion (G : ChartImmersion Z B φ A h)
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (fixed : ∀ y ∈ zeroLocus Z, y ≠ 0 →
      (B.map (eval y)).rank = F.rank ∧
      (withEuler (B.map (eval y)) (jetEuler y)).rank = (withEuler F (jetEuler x)).rank) :
    RankComparison A h x F := by
  constructor
  · have e := constant_rank_at_field_point Z B φ G.hit G.nonvertex F.rank
      (fun y z n => (fixed y z n).1)
    rw [G.spatial,immersion_rank G.J G.injective] at e
    exact e.symm
  · have e := constant_rank_at_field_point Z (withEuler B eulerRows) φ G.hit G.nonvertex
      (withEuler F (jetEuler x)).rank
      (fun y z n => by rw [withEuler_evaluation]; exact (fixed y z n).2)
    rw [immersion_augmented G,immersion_rank G.J G.injective] at e
    exact e.symm

end Ericksen.AppendixJ
