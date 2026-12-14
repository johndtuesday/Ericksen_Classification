import AppendixJ.DenominatorIdeal
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} (G : GenericSlice K Z)

/-- The only use of the projective cover is to put each coordinate
power into the denominator ideal. A single high grade then suffices. -/
theorem stable_grade {a : K}
    (powers : ∀ i, ∃ n : ℕ, X i ^ n ∈ Ideal.span (homogeneousDenominators G a)) :
    ∃ n, ∀ z ∈ gradeImage G n, a * z ∈ gradeImage G n := by
  choose N h using powers
  let n := (∑ i, N i * cylinderWeight i) + 1
  refine ⟨n,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have d := high_grade_in_ideal _ N h (Nat.lt_succ_self _) hp
  have e := grade_of_denominator_ideal G d n 1
  rw [one_mul,IsWeightedHomogeneous.weightedHomogeneousComponent_same hp] at e
  exact e

/-- A nonzero finite-dimensional space preserved by multiplication
forces its multiplier to be a complex scalar. -/
theorem scalar_of_stable_space (W : Submodule ℂ K) (fg : W.FG) (one : (1 : K) ∈ W)
    (a : K) (pres : ∀ z ∈ W, a * z ∈ W) : ∃ c : ℂ, algebraMap ℂ K c = a := by
  have nonzero : W ≠ ⊥ := by
    intro e
    rw [e] at one
    exact one_ne_zero one
  have alg : IsIntegral ℂ a := isIntegral_of_smul_mem_submodule W nonzero fg a pres
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := integralClosure ℂ K)).2 ⟨a,alg⟩
  exact ⟨c,congrArg Subtype.val hc⟩

theorem GenericSlice.scalar_regular (c : ℂ) (y : ProjectiveReading Z) :
    algebraMap ℂ K c ∈ G.ring y.q y.x := by
  have h : G.localMap y.q (C c) = algebraMap ℂ K c :=
    (orbitEval G.φ (G.φ (X y.q))⁻¹).commutes c
  rw [← h]
  exact (localPolynomial (G.localMap y.q) (eval y.x) (C c)).property

variable (cover : CoversPuncture Z)
  (graded : ∀ f ∈ Z, ∀ n, weightedHomogeneousComponent cylinderWeight n f ∈ Z)
include cover graded

/-- A rational function regular in every normalized local ring is
constant. No smoothness, dimension or intersection formula is assumed. -/
theorem GenericSlice.global_constant (a : K)
    (reg : ∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) :
    ∃ c : ℂ, algebraMap ℂ K c = a := by
  obtain ⟨n,h⟩ := stable_grade G (coordinate_power_denominator G cover graded reg)
  exact scalar_of_stable_space _ (gradeImage_finite G n) (gradeImage_one G n) a h

theorem GenericSlice.regular_everywhere_iff (a : K) :
    (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) ↔ ∃ c : ℂ, algebraMap ℂ K c = a :=
  ⟨G.global_constant cover graded a,fun ⟨c,e⟩ => e ▸ G.scalar_regular c⟩

/-- Supply the global unit law in the scale atlas. -/
theorem GenericSlice.global_units : G.globalUnits := by
  intro a _ reg y
  obtain ⟨c,rfl⟩ := G.global_constant cover graded a reg
  rw [← map_inv₀]
  exact G.scalar_regular _ y

end Ericksen.AppendixJ
