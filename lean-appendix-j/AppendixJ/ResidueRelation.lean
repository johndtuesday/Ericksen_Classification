import AppendixJ.BranchParameter

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Polynomial
variable {R B V : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup V] [Module B V]

/-- Repeated differentiation of a polynomial vanishing in the residue
field finds a simple relation. The leading term survives because the
residue characteristic is zero. -/
theorem simple_relation_step (P : Ideal B) [hP : P.IsPrime]
    (char : ∀ n : ℕ, 0 < n → (n : B) ∉ P) (x : B)
    (p : R[X]) (hp : aeval x p ∈ P) (lead : algebraMap R B p.leadingCoeff ∉ P) :
    ∃ q : R[X], aeval x q ∈ P ∧ aeval x (derivative q) ∉ P := by
  by_cases e : p.natDegree = 0
  · have eq : aeval x p = algebraMap R B p.leadingCoeff := by
      rw [← coeff_natDegree,e]
      exact (congrArg (aeval x) (eq_C_of_natDegree_eq_zero e)).trans (aeval_C x _)
    exact (lead (eq ▸ hp)).elim
  by_cases bad : aeval x (derivative p) ∈ P
  · have lim := natDegree_derivative_lt e
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero e
    change p.natDegree = n+1 at en
    have high : algebraMap R B ((derivative p).coeff n) ∉ P := by
      rw [coeff_derivative,← en,coeff_natDegree,map_mul,map_add,map_natCast,map_one]
      intro h
      exact (hP.mem_or_mem h).elim lead (by simpa using char (n+1) (by omega))
    have deg : (derivative p).natDegree = n := by
      have lower : n ≤ (derivative p).natDegree := by
        apply le_of_not_gt
        intro lt
        exact high (by rw [coeff_eq_zero_of_natDegree_lt lt,map_zero]; exact P.zero_mem)
      omega
    exact simple_relation_step P char x (derivative p) bad (by rwa [← coeff_natDegree,deg])
  · exact ⟨p,hp,bad⟩
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt e

theorem simple_residue_relation (R : Type) [CommRing R] [Algebra R B] [Module.Finite R B]
    (P : Ideal B) [hP : P.IsPrime] (char : ∀ n : ℕ, 0 < n → (n : B) ∉ P) (x : B) :
    ∃ q : R[X], aeval x q ∈ P ∧ aeval x (derivative q) ∉ P := by
  obtain ⟨p,hp,e⟩ := IsIntegral.of_finite R x
  change aeval x p = 0 at e
  refine simple_relation_step P char x p (by rw [e]; exact P.zero_mem) ?_
  rw [hp.leadingCoeff,map_one]
  exact (Ideal.ne_top_iff_one _).mp hP.ne_top

theorem inverse_mod_prime (P : Ideal B) [hP : P.IsMaximal] {c : B} (hc : c ∉ P) :
    ∃ b : B, 1-b*c ∈ P := by
  have h : P ⊔ Ideal.span {c} = ⊤ :=
    hP.out.2 _ (lt_of_le_of_ne le_sup_left (fun eq =>
      hc ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans eq.ge))))
  obtain ⟨a,ha,u,hu,e⟩ := Submodule.mem_sup.mp (show (1 : B) ∈ P ⊔ Ideal.span {c} by rw [h]; trivial)
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hu
  exact ⟨b,by rw [mul_comm b,← e,add_sub_cancel_right]; exact ha⟩

end Ericksen.AppendixJ
