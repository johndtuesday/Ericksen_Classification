import AppendixJ.ResidueRelation

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Polynomial
variable {R B V : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup V] [Module B V]

variable (D : B →+ V) (leib : ∀ a b, D (a*b) = a • D b + b • D a)
  (N : Submodule B V) (base : ∀ r : R, D (algebraMap R B r) ∈ N)

def branchRows : Submodule B V := N ⊔ Submodule.span B (Set.range D)

theorem branchRows_mem (b : B) : D b ∈ branchRows D N :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self b))

include leib base

theorem branchRows_finite [Module.Finite R B] (fg : N.FG) : (branchRows D N).FG := by
  obtain ⟨s,hs⟩ := (show (⊤ : Submodule R B).FG from Module.Finite.fg_top)
  let M := N ⊔ Submodule.span B (D '' (s : Set B))
  have le : branchRows D N ≤ M := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    have mem : b ∈ Submodule.span R (s : Set B) := by rw [hs]; trivial
    induction mem using Submodule.span_induction with
    | mem x hx => exact Submodule.mem_sup_right (Submodule.subset_span ⟨x,hx,rfl⟩)
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ h k => rw [map_add]; exact M.add_mem h k
    | smul r x _ h =>
      rw [Algebra.smul_def,leib]
      exact M.add_mem (M.smul_mem _ h) (M.smul_mem _ (Submodule.mem_sup_left (base r)))
  have eq : branchRows D N = M :=
    le_antisymm le (sup_le_sup_left (Submodule.span_mono (Set.image_subset_range _ _)) _)
  rw [eq]
  exact fg.sup (Submodule.fg_span (s.finite_toSet.image D))

theorem polynomial_mod_base (x : B) (p : R[X]) :
    D (aeval x p) - aeval x (derivative p) • D x ∈ N := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_smul,sub_zero]; exact base a
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,add_smul,add_sub_add_comm]
    exact N.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval x),map_mul (aeval x) (derivative _) X,aeval_X,leib,
      add_smul,add_comm _ (aeval x (C a * X ^ n) • D x),add_sub_add_left_eq_sub,mul_comm _ x,mul_smul,← smul_sub]
    exact N.smul_mem x ih

omit base in
theorem differential_square (P : Ideal B) {x : B} (hx : x ∈ P * P) :
    D x ∈ P • branchRows D N := by
  change x ∈ P • (P : Submodule B B) at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,leib]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul ha (branchRows_mem D N b))
      (Submodule.smul_mem_smul hb (branchRows_mem D N a))
  · intro a b ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb

end Ericksen.AppendixJ
