import AppendixJ.BranchDifferentials

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Polynomial
variable {R B V : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup V] [Module B V]

variable (D : B →+ V) (leib : ∀ a b, D (a*b) = a • D b + b • D a)
  (N : Submodule B V) (base : ∀ r : R, D (algebraMap R B r) ∈ N)

variable (P : Ideal B) [hP : P.IsMaximal] (char : ∀ n : ℕ, 0 < n → (n : B) ∉ P)
  (t : B) (ht : t ∈ P) (line : ∀ x ∈ P, ∃ r : B, x - r*t ∈ P*P)

include leib ht line

omit hP in
theorem branch_ideal_row {x : B} (hx : x ∈ P) :
    D x ∈ (N ⊔ Submodule.span B {D t}) ⊔ P • branchRows D N := by
  obtain ⟨r,hr⟩ := line x hx
  have h := differential_square D leib N P hr
  rw [map_sub,leib] at h
  have h' := Submodule.add_mem _ h (Submodule.smul_mem_smul ht (branchRows_mem D N r))
  rw [← sub_sub,sub_add_cancel] at h'
  exact Submodule.mem_sup.mpr ⟨r • D t,Submodule.mem_sup_right
    (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩),_,h',add_sub_cancel _ _⟩

include char base
variable [Module.Finite R B]

theorem branch_all_rows :
    branchRows D N ≤ (N ⊔ Submodule.span B {D t}) ⊔ P • branchRows D N := by
  let L := (N ⊔ Submodule.span B {D t}) ⊔ P • branchRows D N
  have inc : N ≤ L := le_sup_left.trans le_sup_left
  apply sup_le inc
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hp,nz⟩ := simple_residue_relation R P char x
  have h : aeval x (derivative p) • D x ∈ L := by
    have hh := L.sub_mem (branch_ideal_row D leib N P t ht line hp)
      (inc (polynomial_mod_base D leib N base x p))
    rwa [sub_sub_cancel] at hh
  obtain ⟨b,hb⟩ := inverse_mod_prime P nz
  have hh := L.add_mem (Submodule.mem_sup_right
    (Submodule.smul_mem_smul hb (branchRows_mem D N x))) (L.smul_mem b h)
  rw [← mul_smul,← add_smul,sub_add_cancel,one_smul] at hh
  exact hh

open scoped Pointwise

/-- A single scalar outside P clears every row at once. Only dt
can contribute a new direction modulo the target rows. -/
theorem one_branch_row (fg : N.FG) :
    ∃ c : B, c ∉ P ∧ ∀ x, ∃ r : B, c • D x - r • D t ∈ N := by
  obtain ⟨c,hc,h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (branchRows_finite D leib N base fg) le_rfl (branch_all_rows D leib N base P char t ht line)
  refine ⟨c,fun bad => (Ideal.ne_top_iff_one P).mp hP.ne_top ?_,fun x => ?_⟩
  · simpa using P.sub_mem bad hc
  have hx := h (Submodule.smul_mem_pointwise_smul _ c _ (branchRows_mem D N x))
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨r,by rwa [← e,add_sub_cancel_right]⟩

end Ericksen.AppendixJ
