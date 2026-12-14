import AppendixJ.RadixDigits

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev Fn := ℝ → ℝ → ℝ

/-- An expansion can have repeated monomials. Only total coefficient
mass and the exponent of the first variable have to be bounded. -/
def Bound (f : Fn) (m d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℤ) (p q : ι → ℕ),
    (∑ i, (w i).natAbs) ≤ m ∧ (∀ i, p i ≤ d) ∧
      ∀ h u, f h u = ∑ i, (w i : ℝ)*h^(p i)*u^(q i)

variable {f g : Fn} {m n d e : ℕ}

theorem Bound.weaken (b : Bound f m d) (sm : m ≤ n) (sd : d ≤ e) : Bound f n e := by
  obtain ⟨ι,t,w,p,q,a,c,h⟩ := b
  exact ⟨ι,t,w,p,q,a.trans sm,fun i => (c i).trans sd,h⟩

theorem monomial (z : ℤ) (i j : ℕ) :
    Bound (fun h u => (z:ℝ)*h^i*u^j) z.natAbs i :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => i,fun _ => j,by simp,by simp,by simp⟩

theorem constant (z : ℤ) : Bound (fun _ _ => (z:ℝ)) z.natAbs 0 := by
  simpa using monomial z 0 0

theorem first : Bound (fun h _ => h) 1 1 := by simpa using monomial 1 1 0
theorem second : Bound (fun _ u => u) 1 0 := by simpa using monomial 1 0 1

theorem Bound.neg (a : Bound f m d) : Bound (fun h u => -f h u) m d := by
  obtain ⟨ι,t,w,p,q,c,l,r⟩ := a
  refine ⟨ι,t,fun i => -w i,p,q,by simpa using c,l,?_⟩
  intro h u
  simp [r,sum_neg_distrib]

theorem Bound.add (a : Bound f m d) (b : Bound g n e) :
    Bound (fun h u => f h u + g h u) (m+n) (max d e) := by
  obtain ⟨ι,t,w,p,q,c,l,r⟩ := a
  obtain ⟨κ,s,v,x,y,k,j,z⟩ := b
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim w v,Sum.elim p x,Sum.elim q y,?_,?_,?_⟩
  · simpa [Fintype.sum_sum_type] using Nat.add_le_add c k
  · rintro (i|i)
    · exact (l i).trans (le_max_left _ _)
    · exact (j i).trans (le_max_right _ _)
  · intro h u
    simp [Fintype.sum_sum_type,r,z]

theorem Bound.sub (a : Bound f m d) (b : Bound g n e) :
    Bound (fun h u => f h u - g h u) (m+n) (max d e) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem Bound.mul (a : Bound f m d) (b : Bound g n e) :
    Bound (fun h u => f h u * g h u) (m*n) (d+e) := by
  obtain ⟨ι,t,w,p,q,c,l,r⟩ := a
  obtain ⟨κ,s,v,x,y,k,j,z⟩ := b
  refine ⟨ι × κ,inferInstance,fun i => w i.1*v i.2,fun i => p i.1+x i.2,
    fun i => q i.1+y i.2,?_,fun i => Nat.add_le_add (l _) (j _),?_⟩
  · have eq := Nat.mul_le_mul c k
    rw [sum_mul] at eq
    simpa only [Fintype.sum_prod_type,Int.natAbs_mul,mul_sum] using eq
  · intro h u
    dsimp only
    rw [r,z,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul,pow_add,pow_add]
    ring

theorem Bound.pow (a : Bound f m d) (k : ℕ) :
    Bound (fun h u => f h u ^ k) (m^k) (d*k) := by
  induction k with
  | zero => simpa using constant 1
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul a

end
end Ericksen.AppendixJ.Radix
