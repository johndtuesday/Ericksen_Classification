import AppendixJ.OverlapVolumes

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

omit [Algebra ℂ K]

theorem order_coordinates {s : I → Fin 17} (hs : Function.Injective s) :
    ∃ σ : Equiv.Perm I, StrictMono (s ∘ σ) := by
  classical
  let e := Equiv.ofInjective s hs
  let o := Fintype.orderIsoFinOfCardEq (Set.range s)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin m))
  refine ⟨o.toEquiv.trans e.symm,?_⟩
  have eq : s ∘ (o.toEquiv.trans e.symm) = fun i => (o i).val := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (o i))
  rw [eq]
  exact fun _ _ h => o.strictMono h

theorem wedge_repeat (v : Fin 17 → W) {s : I → Fin 17} (hs : ¬Function.Injective s) :
    wedgeValue v s = 0 := by
  obtain ⟨i,j,h,ne⟩ := Function.not_injective_iff.mp hs
  apply det_zero_of_row_eq ne
  exact congrArg v h

theorem wedge_permute (v : Fin 17 → W) (s : I → Fin 17) (σ : Equiv.Perm I) :
    wedgeValue v (s ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : K) * wedgeValue v s :=
  det_permute σ (Matrix.of (fun i => v (s i)))

/-- Keep one order of each subset of the seventeen readings. -/
theorem ordered_wedge_span (A : Subring K) (v : Fin 17 → W) :
    wedgeModule A v = Submodule.span A {u | ∃ s : I → Fin 17, StrictMono s ∧ u = wedgeValue v s} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    by_cases hs : Function.Injective s
    · obtain ⟨σ,hσ⟩ := order_coordinates hs
      have h : wedgeValue v (s ∘ σ) ∈
          Submodule.span A {u | ∃ r : I → Fin 17, StrictMono r ∧ u = wedgeValue v r} :=
        Submodule.subset_span ⟨_,hσ,rfl⟩
      rw [wedge_permute] at h
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using h
    · rw [wedge_repeat v hs]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,_,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self s)

end Ericksen.AppendixJ
