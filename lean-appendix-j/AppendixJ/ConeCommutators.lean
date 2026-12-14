import AppendixJ.StateDerivations
import AppendixJ.ScaleTangent

namespace Ericksen.AppendixJ
open MvPolynomial Matrix
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

/-- The commutator defects are tested only on the seventeen coordinates.
Membership in the radical suffices for their restriction to any component. -/
def BracketEquations (W : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) : Prop :=
  ∀ i j n, stateDeriv B (some i) (B n j) - stateDeriv B (some j) (B n i) -
    ∑ k, bracketRow X i j k * B n k ∈ W

theorem BracketEquations.restrict (h : BracketEquations W B) (le : W ≤ Z) :
    BracketEquations Z B := fun i j n => le (h i j n)

variable (h : PreservesEquations (stateDeriv B) Z)
local notation "π" => Ideal.Quotient.mkₐ ℂ Z
local notation "D" => h.induced
local notation "Q" => P ⧸ Z

theorem stateDeriv_scale_bracket
    (wt : ∀ n i, IsWeightedHomogeneous cylinderWeight (B n i) (cylinderWeight n+1))
    (j : Fin 3) : ⁅stateDeriv B none,stateDeriv B (some j)⁆ = stateDeriv B (some j) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply,stateDeriv_X,stateDeriv_X]
  change stateDeriv B none (B i j) - stateDeriv B (some j) (eulerRows i) = B i j
  rw [stateDeriv_weight _ (wt i j)]
  have e : eulerRows i = (cylinderWeight i : ℂ) • (X i : P) := by
    rw [Algebra.smul_def]
    rfl
  rw [e,Derivation.map_smul,stateDeriv_X,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  exact add_sub_cancel_left _ _

theorem PreservesEquations.scale_bracket
    (wt : ∀ n i, IsWeightedHomogeneous cylinderWeight (B n i) (cylinderWeight n+1))
    (j : Fin 3) : ⁅D none,D (some j)⁆ = D (some j) := by
  ext y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ Z y
  rw [h.induced_bracket,stateDeriv_scale_bracket wt,h.induced_mk]

theorem PreservesEquations.coordinate_bracket (br : BracketEquations Z B)
    (i j : Fin 3) (n : Fin 17) :
    ⁅D (some i),D (some j)⁆ (π (X n)) =
      ∑ k, π (bracketRow X i j k) * D (some k) (π (X n)) := by
  have e := Ideal.Quotient.eq_zero_iff_mem.mpr (br i j n)
  rw [map_sub,map_sub,map_sum] at e
  simp only [map_mul] at e
  rw [Derivation.commutator_apply,h.coordinate,h.coordinate,h.induced_mk,h.induced_mk]
  simp only [h.coordinate]
  exact sub_eq_zero.mp e

theorem PreservesEquations.spatial_bracket (br : BracketEquations Z B)
    (i j : Fin 3) (y : Q) :
    ⁅D (some i),D (some j)⁆ y = ∑ k, π (bracketRow X i j k) * D (some k) y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ Z y
  simp only [quotient_polynomial_chain π _ p,h.coordinate_bracket br,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _

end Ericksen.AppendixJ
