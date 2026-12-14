import AppendixJ.VertexAverage

namespace Ericksen.AppendixJ
variable {J X K : Type} [Field K] [Algebra ℂ K] [DecidableEq J] (P : VertexWeights J X K)

/-- Track only the factors at the vertices actually used. The space L
need not be closed under multiplication by the individual weights. -/
theorem VertexWeights.partial_mem (L : Submodule ℂ K) {q : J} {f : (J → X) → K}
    (omitQ : OmitsVertex q f) (s : List J) (nd : s.Nodup) (w : K) (z : J → X)
    (h : ∀ x : J → X, (∀ i, i ∉ s → x i = z i) →
      w * (∏ i ∈ s.toFinset.erase q, P.w i (x i)) * f x ∈ L) :
    w * P.eval s f z ∈ L := by
  induction s generalizing w z with
  | nil => simpa [VertexWeights.eval] using h z (fun _ _ => rfl)
  | cons i s ih =>
    obtain ⟨n,ns⟩ := List.nodup_cons.mp nd
    by_cases e : i = q
    · subst i
      rw [P.drop q s omitQ]
      apply ih ns
      intro x agree
      have nq : q ∉ s.toFinset := by simpa using n
      have xx := h x (fun j hj => agree _ (fun h' => hj (List.mem_cons_of_mem _ h')))
      simpa only [List.toFinset_cons,Finset.erase_insert nq,Finset.erase_eq_of_not_mem nq] using xx
    · rw [VertexWeights.eval,Finset.mul_sum]
      refine Submodule.sum_mem _ (fun a _ => ?_)
      rw [← mul_assoc]
      apply ih ns
      intro x eq
      have xi : x i = a := (eq i n).trans (Function.update_self ..)
      have agree (j : J) (hj : j ∉ i :: s) : x j = z j := by
        have ji : j ≠ i := fun h => hj (List.mem_cons.mpr (Or.inl h))
        exact (eq j (fun u => hj (List.mem_cons_of_mem _ u))).trans (Function.update_of_ne ji _ _)
      have ni : i ∉ s.toFinset.erase q := fun u =>
        n (List.mem_toFinset.mp (Finset.mem_of_mem_erase u))
      have H := h x agree
      rw [List.toFinset_cons,Finset.erase_insert_of_ne e,Finset.prod_insert ni,xi,← mul_assoc] at H
      exact H

variable [Fintype J]

noncomputable def VertexWeights.average (z : J → X) : ((J → X) → K) →ₗ[ℂ] K :=
  P.linear Finset.univ.toList z

theorem VertexWeights.average_const (z : J → X) (c : K) :
    P.average z (fun _ => c) = c := P.eval_const _ _ _

theorem VertexWeights.average_mem (L : Submodule ℂ K) {q : J} {f : (J → X) → K}
    (omitQ : OmitsVertex q f) (z : J → X)
    (h : ∀ x : J → X, (∏ i ∈ Finset.univ.erase q, P.w i (x i)) * f x ∈ L) :
    P.average z f ∈ L := by
  have e := P.partial_mem L omitQ Finset.univ.toList (Finset.nodup_toList _) 1 z
    (fun x _ => by simpa using h x)
  rw [one_mul] at e
  exact e

end Ericksen.AppendixJ
