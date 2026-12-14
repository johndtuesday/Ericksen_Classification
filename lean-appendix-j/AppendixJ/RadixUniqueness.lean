import AppendixJ.RadixExpansion

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {f g : Fn} {m d : ℕ}

/-- A single integer evaluation suffices when the coefficient mass
bounds all carries and the first degree fits in one block. -/
theorem Bound.unique (a : Bound f m d) (b : ℤ) (r : ℕ)
    (sm : m < b.natAbs) (sd : d < r)
    (z : f b (↑(b^r) : ℝ) = 0) (h u : ℝ) : f h u = 0 := by
  classical
  obtain ⟨ι,t,w,p,q,mass,deg,eq⟩ := a
  let k (i : ι) := p i + r*q i
  have v : ∑ i, w i*b^(k i) = 0 := by
    apply (Int.cast_injective : Function.Injective (fun x : ℤ => (x:ℝ)))
    rw [Int.cast_sum,Int.cast_zero,← z,eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [k,pow_add,pow_mul,Int.cast_mul,Int.cast_pow,mul_assoc]
  have nz : b ≠ 0 := by intro e; simp [e] at sm
  have rep := decode b nz w univ k (univ.sup k)
    (fun i e => le_sup e) (mass.trans_lt sm) v (fun l => h^(l%r)*u^(l/r))
  rw [eq]
  refine Eq.trans (sum_congr rfl ?_) rep
  intro i _
  have a := (deg i).trans_lt sd
  have rr : 0 < r := Nat.zero_lt_of_lt sd
  dsimp only [k]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.add_mul_div_left _ _ rr,
    Nat.div_eq_of_lt a,zero_add,mul_assoc]

theorem Bound.sum {ι : Type} (s : Finset ι) (v : ι → Fn)
    (a : ∀ i ∈ s, Bound (v i) m d) :
    Bound (fun h u => ∑ i ∈ s, v i h u) (s.card*m) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant 0).weaken le_rfl (Nat.zero_le d)
  | @insert i s e ih =>
    have t := (a i (mem_insert_self _ _)).add
      (ih fun j k => a j (mem_insert_of_mem k))
    simpa only [sum_insert e,card_insert_of_not_mem e,add_mul,one_mul,
      max_self,add_comm m] using t

theorem Bound.product {ι : Type} (s : Finset ι) (v : ι → Fn) (D : ι → ℕ)
    (a : ∀ i ∈ s, Bound (v i) m (D i)) :
    Bound (fun h u => ∏ i ∈ s, v i h u) (m^s.card) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 1
  | @insert i s e ih =>
    have t := (a i (mem_insert_self _ _)).mul
      (ih fun j k => a j (mem_insert_of_mem k))
    simpa only [prod_insert e,sum_insert e,card_insert_of_not_mem e,pow_succ',
      Nat.succ_eq_add_one] using t

end
end Ericksen.AppendixJ.Radix
