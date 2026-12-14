import AppendixJ.TwistLift

namespace Ericksen.AppendixJ
open Module
set_option maxHeartbeats 1200000

/-- Three successive images in a filtration. Containment of the
specified spaces in the images suffices throughout. -/
theorem three_quotients {K E : Type} [Field K] [Algebra ℂ K] [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] (f g h : E →ₗ[ℂ] K)
    (U V W : Submodule ℂ K)
    (first : ∀ t ∈ U, ∃ x, f x = t)
    (second : ∀ t ∈ V, ∃ x, f x = 0 ∧ g x = t)
    (third : ∀ t ∈ W, ∃ x, f x = 0 ∧ g x = 0 ∧ h x = t) :
    finrank ℂ U + finrank ℂ V + finrank ℂ W ≤ finrank ℂ E := by
  let g' := g.comp (LinearMap.ker f).subtype
  let h' := (h.comp (LinearMap.ker f).subtype).comp (LinearMap.ker g').subtype
  have i : U ≤ LinearMap.range f := first
  have j : V ≤ LinearMap.range g' := by
    intro t ht
    obtain ⟨x,hx,e⟩ := second t ht
    exact ⟨⟨x,hx⟩,e⟩
  have k : W ≤ LinearMap.range h' := by
    intro t ht
    obtain ⟨x,hx,hy,e⟩ := third t ht
    exact ⟨⟨⟨x,hx⟩,hy⟩,e⟩
  have a := Submodule.finrank_mono i
  have b := Submodule.finrank_mono j
  have c := Submodule.finrank_mono k
  have r := f.finrank_range_add_finrank_ker
  have s := g'.finrank_range_add_finrank_ker
  have u := h'.finrank_range_le
  omega

variable {K : Type} [Field K] [Algebra ℂ K]

noncomputable def twistPair (T : Submodule ℂ K) (v : Fin 3 → K) : (Fin 3 → T) →ₗ[ℂ] K where
  toFun x := v ⬝ᵥ (fun i => (x i : K))
  map_add' x y := by
    change v ⬝ᵥ ((fun i => (x i : K)) + (fun i => (y i : K))) = _
    rw [dotProduct_add]
  map_smul' c x := by
    change v ⬝ᵥ (c • (fun i => (x i : K))) = c • (v ⬝ᵥ (fun i => (x i : K)))
    rw [dotProduct_smul]

theorem twist_dimension (T U V W : Submodule ℂ K) (fin : T.FG)
    (v p q : Fin 3 → K)
    (first : ∀ t ∈ U, ∃ x : Fin 3 → K, (∀ i, x i ∈ T) ∧ v ⬝ᵥ x = t)
    (second : ∀ t ∈ V, ∃ x : Fin 3 → K, (∀ i, x i ∈ T) ∧ v ⬝ᵥ x = 0 ∧ p ⬝ᵥ x = t)
    (third : ∀ t ∈ W, ∃ x : Fin 3 → K, (∀ i, x i ∈ T) ∧
      v ⬝ᵥ x = 0 ∧ p ⬝ᵥ x = 0 ∧ q ⬝ᵥ x = t) :
    finrank ℂ U + finrank ℂ V + finrank ℂ W ≤ 3 * finrank ℂ T := by
  letI : FiniteDimensional ℂ T := Module.Finite.iff_fg.mpr fin
  have dim : finrank ℂ (Fin 3 → T) = 3 * finrank ℂ T := by
    simp [finrank_pi_fintype]
  rw [← dim]
  refine three_quotients (twistPair T v) (twistPair T p) (twistPair T q) U V W ?_ ?_ ?_
  · intro t ht
    obtain ⟨x,hx,e⟩ := first t ht
    exact ⟨fun i => ⟨x i,hx i⟩,e⟩
  · intro t ht
    obtain ⟨x,hx,e⟩ := second t ht
    exact ⟨fun i => ⟨x i,hx i⟩,e⟩
  · intro t ht
    obtain ⟨x,hx,e⟩ := third t ht
    exact ⟨fun i => ⟨x i,hx i⟩,e⟩

end Ericksen.AppendixJ
