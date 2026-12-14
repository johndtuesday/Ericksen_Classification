import AppendixJ.PunctureRanks
import AppendixJ.ConeDifferential
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import AppendixJ.WeightSeparation

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1400000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "Dir" => Option (Fin 3)
variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

/-- Three spatial columns and the Euler column, acting on polynomials
before taking a quotient. The extra index none denotes scale. -/
noncomputable def stateDeriv (B : Matrix (Fin 17) (Fin 3) P) (j : Dir) : Derivation ℂ P P :=
  mkDerivation ℂ (fun i => withEuler B eulerRows i j)

theorem stateDeriv_X (B : Matrix (Fin 17) (Fin 3) P) (i : Fin 17) (j : Dir) :
    stateDeriv B j (X i) = withEuler B eulerRows i j := by simp [stateDeriv]

theorem stateDeriv_weight (B : Matrix (Fin 17) (Fin 3) P) {p : P} {n : ℕ}
    (wt : IsWeightedHomogeneous cylinderWeight p n) :
    stateDeriv B none p = (n : ℂ) • p := by
  have e := quotient_polynomial_chain (AlgHom.id ℂ P) (stateDeriv B none) p
  simp only [AlgHom.id_apply,stateDeriv_X,withEuler,eulerRows] at e
  rw [e,Nat.cast_smul_eq_nsmul,← wt.sum_weight_X_mul_pderiv]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℂ,Algebra.smul_def]
  change _ = C (↑(cylinderWeight i) : ℂ) * _
  ring

theorem PreservesEquations.coordinate (h : PreservesEquations (stateDeriv B) Z)
    (i : Fin 17) (j : Dir) :
    h.induced j (Ideal.Quotient.mkₐ ℂ Z (X i)) =
      Ideal.Quotient.mkₐ ℂ Z (withEuler B eulerRows i j) := by
  rw [h.induced_mk,stateDeriv_X]

theorem PreservesEquations.spatial (h : PreservesEquations (stateDeriv B) Z) :
    fieldMatrix (Ideal.Quotient.mkₐ ℂ Z) (fun i : Fin 3 => h.induced (some i)) =
      B.map (Ideal.Quotient.mkₐ ℂ Z) := by
  ext i j
  exact h.coordinate i (some j)

theorem PreservesEquations.augmented (h : PreservesEquations (stateDeriv B) Z) :
    fieldMatrix (Ideal.Quotient.mkₐ ℂ Z) h.induced =
      (withEuler B eulerRows).map (Ideal.Quotient.mkₐ ℂ Z) := by
  ext i j
  exact h.coordinate i j

theorem PreservesEquations.euler_eigen (h : PreservesEquations (stateDeriv B) Z)
    {p : P} {n : ℕ} (wt : IsWeightedHomogeneous cylinderWeight p n) :
    h.induced none (Ideal.Quotient.mkₐ ℂ Z p) =
      (n : ℂ) • Ideal.Quotient.mkₐ ℂ Z p := by
  rw [h.induced_mk,stateDeriv_weight B wt,map_smul]

/-- Separate the finitely many Euler eigenvalues in the quotient.
Tangency to the scale field thus recovers the whole weighted grading. -/
theorem PreservesEquations.split_weight (h : PreservesEquations (stateDeriv B) Z)
    (p : P) (hp : p ∈ Z) (n : ℕ) :
    weightedHomogeneousComponent cylinderWeight n p ∈ Z := by
  classical
  let π := Ideal.Quotient.mkₐ ℂ Z
  let d := fun k => weightedHomogeneousComponent cylinderWeight k p
  let s := (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p).toFinset
  have e : ∑ i ∈ s, d i = p := by
    have sum := sum_weightedHomogeneousComponent cylinderWeight p
    rwa [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p)] at sum
  by_cases hn : n ∈ s
  · have total : ∑ i ∈ s, π (d i) = 0 := by
      rw [← map_sum,e]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp (separate_weight_sum
      (h.induced none).toLinearMap (fun i => π (d i))
      (fun i => h.euler_eigen (weightedHomogeneousComponent_isWeightedHomogeneous i p))
      s total hn)
  · have zero : d n = 0 := by
      by_contra ne
      exact hn ((Set.Finite.mem_toFinset _).mpr ne)
    change d n ∈ Z
    rw [zero]
    exact Z.zero_mem

end Ericksen.AppendixJ
