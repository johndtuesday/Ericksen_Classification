import AppendixJ.ConeCommutators

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "Dir" => Option (Fin 3)
variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  (h : PreservesEquations (stateDeriv B) Z)
  (wt : ∀ n i, IsWeightedHomogeneous cylinderWeight (B n i) (cylinderWeight n+1))
  (br : BracketEquations Z B)
local notation "D" => h.induced
local notation "π" => Ideal.Quotient.mkₐ ℂ Z
local notation "Q" => P ⧸ Z
include wt br

theorem PreservesEquations.spatial_span (i : Dir) :
    ∃ C : Matrix (Fin 3) (Fin 3) Q, ∀ j x,
      ⁅D i,D (some j)⁆ x = ∑ k, D (some k) x * C k j := by
  cases i with
  | none =>
    refine ⟨1,fun j x => ?_⟩
    simp [h.scale_bracket wt,Matrix.one_apply]
  | some i =>
    refine ⟨fun k j => π (bracketRow X i j k),fun j x => ?_⟩
    simpa only [mul_comm] using h.spatial_bracket br i j x

theorem PreservesEquations.full_span (i : Dir) :
    ∃ C : Matrix Dir Dir Q, ∀ j x, ⁅D i,D j⁆ x = ∑ k, D k x * C k j := by
  obtain ⟨A,eq⟩ := h.spatial_span wt br i
  let C : Matrix Dir Dir Q := fun k j =>
    match k,j with
    | none,_ => 0
    | some k,some j => A k j
    | some k,none => if i = some k then -1 else 0
  refine ⟨C,?_⟩
  rintro (_|j) x
  · cases i with
    | none => simp [C,Fintype.sum_option]
    | some i =>
      rw [← lie_skew (D (some i)) (D none),h.scale_bracket wt]
      simp [C,Fintype.sum_option,Derivation.neg_apply]
  · simpa [C,Fintype.sum_option] using eq j x

theorem PreservesEquations.spatial_ideals (k : ℕ) :
    PreservesEquations D (minorIdeal (B.map π) k) := by
  rw [← h.spatial]
  intro i p hp
  obtain ⟨C,eq⟩ := h.spatial_span wt br i
  exact field_minor_stable π (Ideal.Quotient.mkₐ_surjective ℂ Z)
    (fun j : Fin 3 => D (some j)) (D i) C eq k hp

theorem PreservesEquations.full_ideals (k : ℕ) :
    PreservesEquations D (minorIdeal ((withEuler B eulerRows).map π) k) := by
  rw [← h.augmented]
  intro i p hp
  obtain ⟨C,eq⟩ := h.full_span wt br i
  exact field_minor_stable π (Ideal.Quotient.mkₐ_surjective ℂ Z) D (D i) C eq k hp

theorem MinimalPuncture.fixed (M : MinimalPuncture (stateDeriv B) Z) : FixedRanks Z B := by
  intro x hx nx y hy ny
  constructor
  · exact M.rank_constant B (M.stable.spatial_ideals wt br) hy ny hx nx
  · rw [← withEuler_evaluation,← withEuler_evaluation]
    exact M.rank_constant _ (M.stable.full_ideals wt br) hy ny hx nx

end Ericksen.AppendixJ
