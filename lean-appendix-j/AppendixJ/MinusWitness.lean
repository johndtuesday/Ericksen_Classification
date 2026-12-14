import AppendixJ.MinusCharts

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
local notation "Q" => MvPolynomial (Fin 7) ℂ

abbrev Factors := List (Terms × List Term)

def pairs (on : Bool) (j : Fin 7) : Factors → Products
  | [] => []
  | (p,q)::t => (p,omitBefore on j q)::pairs on j t

def powerTerm (j : Fin 7) (e : ℕ) : Terms := [(4096*(e*unitCode j),1)]

/-- The first summand is the negative cleared power. The remaining
summands are products with the rows after the earlier vanishings. -/
def verify (on : Bool) (j : Fin 7) (e : ℕ) (d : Terms) (w : Factors) :=
  (w.all fun t => t.2.all within) &&
    check 9 ((d,powerTerm j e)::pairs on j w)

variable {B : Type} [CommRing B]

theorem basis_power (a r : B) (x : Fin 7 → B) (i : Fin 7) {e : ℕ} (h : e ≤ 4) :
    mon (point a r x) 7 (e*unitCode i) = x i^e := by
  induction e with
  | zero =>
    have base : ∀ n, mon (point a r x) n 0 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [mon,ih]
    rw [zero_mul,base,pow_zero]
  | succ e ih =>
    have he : e ≤ 3 := by omega
    have sm : small 7 (e*unitCode i) = true := by
      interval_cases e <;> fin_cases i <;> decide
    rw [Nat.succ_mul,mon_add _ _ _ _ sm (basis_small _),ih (by omega),basis,pow_succ]

theorem powerValue (a r : B) (x : Fin 7 → B) (j : Fin 7) {e : ℕ} (h : e ≤ 4) :
    value 9 (point a r x) (powerTerm j e) = x j^e := by
  have eq : 4096*(e*unitCode j) = 0+64*(0+64*(e*unitCode j)) := by ring
  rw [powerTerm,value,eq,decode _ _ _ (by decide) (by decide),basis_power _ _ _ _ h]
  simp [value]

theorem vanishing (on : Bool) (a r : ℂ) (j : Fin 7) (f : Q →+* B)
    (early : ∀ i, i < j → f (X i) = 0) (w : Factors)
    (h : (w.all fun t => t.2.all within) = true)
    (z : ∀ t ∈ w, f (polynomial on a r t.2) = 0) :
    Sparse.sum 9 (point (f (C a)) (f (C r)) (f ∘ X)) (pairs on j w) = 0 := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨p,q⟩
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [pairs,Sparse.sum,image _ _ _ _ _ early _ h.1, z (p,q) (by simp),mul_zero,zero_add]
    exact ih h.2 (fun t ht => z t (List.mem_cons_of_mem _ ht))

end Ericksen.AppendixJ.Minus
