import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace Ericksen.AppendixJ
open Module

/-- In a finite sum of Euler eigenvectors of distinct natural weights,
vanishing of the sum forces the vanishing of every summand. -/
theorem separate_weight_sum {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    (E : Module.End K W) (v : ℕ → W) (weights : ∀ i, E (v i) = (i : K) • v i)
    (s : Finset ℕ) (vanish : ∑ i ∈ s, v i = 0) {k : ℕ} (hk : k ∈ s) : v k = 0 := by
  classical
  let A := fun i : ℕ => E.eigenspace (i : K)
  have belongs (i : ℕ) : v i ∈ A i := Module.End.mem_eigenspace_iff.mpr (weights i)
  have independent : iSupIndep A := E.eigenspaces_iSupIndep.comp Nat.cast_injective
  let t := s.erase k
  have outside : k ∉ (t : Set ℕ) := Finset.not_mem_erase _ _
  have apart := independent.disjoint_biSup outside
  apply Submodule.disjoint_def.mp apart (v k) (belongs k)
  have total := (Finset.sum_erase_add _ _ hk).trans vanish
  have eq : v k = -(∑ i ∈ t, v i) := eq_neg_of_add_eq_zero_right total
  rw [eq]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i owned
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem owned (belongs i))

end Ericksen.AppendixJ
