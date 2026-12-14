import AppendixJ.MinusWitness
import AppendixJ.MinusTable

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 16000
local notation "Q" => MvPolynomial (Fin 7) ℂ

/-- Only the first two digits are used for the overall scalar. -/
def scalar (a r : ℂ) : Terms → ℂ
  | [] => 0
  | (k,c)::t => c * (a^(k%64) * r^(k/64)) + scalar a r t

def scalarOnly (d : Terms) := d.all fun p => p.1 < 4096

theorem scalar_image {B : Type} [CommRing B] (a r : ℂ) (x : Fin 7 → B)
    (f : ℂ →+* B) (d : Terms) (h : scalarOnly d = true) :
    value 9 (point (f a) (f r) x) d = f (scalar a r d) := by
  induction d with
  | nil => simp [value,scalar]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    simp only [scalarOnly,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have eq : mon (point (f a) (f r) x) 9 k = f a^(k%64) * f r^(k/64) := by
      have u := decode (f a) (f r) x (Nat.mod_lt k (by decide : 0 < 64))
        (show k/64 < 64 by omega) 0
      rw [show k%64 + 64*(k/64 + 64*0) = k by omega] at u
      have m : ∀ n, mon (point (f a) (f r) x) n 0 = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [mon,ih]
      rwa [m,mul_one] at u
    rw [scalar,value,ih h.2,eq]
    simp

def forms (on : Bool) (a r : ℂ) := polynomial on a r '' {t | t ∈ table}
def stage (on : Bool) (a r : ℂ) (j : Fin 7) :=
  Ideal.span (forms on a r ∪ (X : Fin 7 → Q) '' {i | i < j})

/-- The list of permitted rows is fixed independently of the witnesses. -/
theorem member {on : Bool} {j : Fin 7} {e : ℕ} {a r : ℂ}
    {d : Terms} {w : Factors} (check : verify on j e d w = true) (he : e ≤ 4)
    (hd : scalarOnly d = true) (nz : scalar a r d ≠ 0)
    (used : ∀ t ∈ w, t.2 ∈ table) :
    X j ^ e ∈ stage on a r j := by
  let I := stage on a r j
  let f := Ideal.Quotient.mk I
  have early (i : Fin 7) (lt : i < j) : f (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inr ⟨i,lt,rfl⟩))
  have lifted (t) (ht : t ∈ w) : f (polynomial on a r t.2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl ⟨t.2,used t ht,rfl⟩))
  rw [verify,Bool.and_eq_true] at check
  have y := Sparse.identity _ (point (f (C a)) (f (C r)) (f ∘ X)) check.2
  rw [Sparse.sum,vanishing on a r j f early w check.1 lifted,add_zero,
    powerValue _ _ _ _ he] at y
  have eq := scalar_image a r (f ∘ X) (f.comp C) d hd
  have unit : IsUnit (value 9 (point (f (C a)) (f (C r)) (f ∘ X)) d) :=
    eq.symm ▸ ((isUnit_iff_ne_zero.mpr nz).map (f.comp C))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow]
  exact unit.mul_right_eq_zero.mp y

end
end Ericksen.AppendixJ.Minus
