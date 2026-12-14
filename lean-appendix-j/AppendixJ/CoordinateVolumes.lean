import AppendixJ.ProjectionBasis

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)

section
omit [Algebra ℂ K]
variable {A : Subring K} {v : Fin 17 → Fin m → K}

/-- The coefficients of wedges of the seventeen coordinate differentials. -/
noncomputable def wedgeValue (v : Fin 17 → W) (s : I → Fin 17) : K :=
  (Matrix.of (fun i => v (s i))).det

def wedgeModule (A : Subring K) (v : Fin 17 → W) : Submodule A K :=
  Submodule.span A (Set.range (wedgeValue v))

theorem wedge_row (M : Matrix I I K) (j : I)
    (h : ∀ k, (M.updateRow j (v k)).det ∈ wedgeModule A v)
    {x : W} (hx : x ∈ Submodule.span A (Set.range v)) :
    (M.updateRow j x).det ∈ wedgeModule A v := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k,rfl⟩ := ha
    exact h k
  | zero =>
    have e := det_updateRow_smul M j (0 : K) (0 : W)
    rw [zero_smul,zero_mul] at e
    rw [e]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [det_updateRow_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Subring.smul_def,det_updateRow_smul]
    exact (wedgeModule A v).smul_mem c ha

theorem wedge_expand (M : Matrix I I K) (s : Finset I)
    (expand : ∀ i ∈ s, M i ∈ Submodule.span A (Set.range v))
    (fixed : ∀ i ∉ s, M i ∈ Set.range v) : M.det ∈ wedgeModule A v := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    choose f hf using fun i => fixed i (by simp)
    have e : M = Matrix.of (fun i => v (f i)) := by
      funext i
      exact (hf i).symm
    rw [e]
    exact Submodule.subset_span ⟨f,rfl⟩
  | @insert j s hj ih =>
    have step (k : Fin 17) : (M.updateRow j (v k)).det ∈ wedgeModule A v := by
      apply ih
      · intro i hi
        have ne : i ≠ j := fun h => hj (h ▸ hi)
        rw [updateRow_ne ne]
        exact expand _ (Finset.mem_insert_of_mem hi)
      intro i hi
      by_cases e : i = j
      · subst i
        rw [updateRow_self]
        exact Set.mem_range_self _
      · rw [updateRow_ne e]
        exact fixed i (by simp [e,hi])
    have a := wedge_row M j step (expand j (Finset.mem_insert_self _ _))
    rwa [updateRow_eq_self] at a

theorem wedge_mem (M : Matrix I I K) (h : ∀ i, M i ∈ Submodule.span A (Set.range v)) :
    M.det ∈ wedgeModule A v :=
  wedge_expand M Finset.univ (fun i _ => h i) (by simp)

end

variable (ψ : P →ₐ[ℂ] K) (Δ : Fin m → Derivation ℂ K K)

noncomputable def coordinateRows (ψ : P →ₐ[ℂ] K) (Δ : I → Derivation ℂ K K) :
    Fin 17 → W := fun i => differentialRow Δ (ψ (X i))

noncomputable def polynomialRows (ψ : P →ₐ[ℂ] K) (Δ : I → Derivation ℂ K K) :
    Submodule ψ.range.toSubring W :=
  Submodule.span ψ.range.toSubring (Set.range (coordinateRows ψ Δ))

theorem coordinate_differential (a : K) (ha : a ∈ ψ.range) :
    differentialRow Δ a ∈ polynomialRows ψ Δ := by
  obtain ⟨p,rfl⟩ := ha
  change differentialRow Δ (ψ p) ∈ polynomialRows ψ Δ
  induction p using MvPolynomial.induction_on with
  | C c =>
    have z : differentialRow Δ (ψ (C c)) = 0 := by
      funext i
      rw [show ψ (C c) = _ from ψ.commutes c]
      exact (Δ i).map_algebraMap c
    rw [z]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    have e : differentialRow Δ (ψ (p+q)) = differentialRow Δ (ψ p) + differentialRow Δ (ψ q) := by
      funext i
      simp only [differentialRow,map_add,Pi.add_apply]
    rw [e]
    exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,differentialRow_mul]
    exact (polynomialRows ψ Δ).add_mem
      ((polynomialRows ψ Δ).smul_mem (⟨ψ p,p,rfl⟩ : ψ.range.toSubring)
        (Submodule.subset_span (Set.mem_range_self i)))
      ((polynomialRows ψ Δ).smul_mem (⟨ψ (X i),X i,rfl⟩ : ψ.range.toSubring) hp)

theorem fraction_differential {b a : K} (hb : b ∈ ψ.range) (h : b*a ∈ ψ.range) :
    (b*b) • differentialRow Δ a ∈ polynomialRows ψ Δ := by
  have e := (polynomialRows ψ Δ).sub_mem
    ((polynomialRows ψ Δ).smul_mem (⟨b,hb⟩ : ψ.range.toSubring)
      (coordinate_differential ψ Δ _ h))
    ((polynomialRows ψ Δ).smul_mem (⟨b*a,h⟩ : ψ.range.toSubring)
      (coordinate_differential ψ Δ _ hb))
  rw [Subring.smul_def,Subring.smul_def,differentialRow_mul,smul_add,
    ← MulAction.mul_smul,← MulAction.mul_smul,add_sub_cancel_right] at e
  exact e

end Ericksen.AppendixJ
