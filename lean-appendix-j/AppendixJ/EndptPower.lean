import AppendixJ.EndptTable

/-! A certificate gives the multipliers for one successive membership.
We pass to the quotient by the rows and precisely the earlier coordinates.
This keeps the order of the eight vanishings in the statement. -/
namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix Minus.Sparse
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
local notation "Q" => MvPolynomial (Fin 8) ℂ

structure Factor where
  row : Fin 40
  key : ℕ
  coeff : Form

def basisKey (i : Fin 8) : ℕ := 64^(7-i.val)

def pairKey (c : Cut) (t : Term) := basisKey (slot c t.i) + basisKey (slot c t.j)

def rows (c : Cut) (h u : ℝ) : Set Q :=
  Set.range (fun i => polynomial c h u (numerator i))

def stage (c : Cut) (h u : ℝ) (j : Fin 8) :=
  Ideal.span (rows c h u ∪ (X : Fin 8 → Q) '' {i | i < j})

def insertRow (c : Cut) (j : Fin 8) (m : Factor) : List Term → Sums → Sums
  | [], l => l
  | t :: ts, l =>
    if slot c t.i < j ∨ slot c t.j < j then insertRow c j m ts l
    else put (m.key + pairKey c t) (m.coeff.mul (atCut c t)) (insertRow c j m ts l)

def insertAll (c : Cut) (j : Fin 8) : List Factor → Sums → Sums
  | [], l => l
  | m :: ms, l => insertRow c j m (numerator m.row) (insertAll c j ms l)

def checkPower (c : Cut) (j : Fin 8) (e : ℕ) (d : Form) (w : List Factor) :=
  (w.all fun m => small 8 m.key) &&
    clear (insertAll c j w (put (e*basisKey j) d.opp .nil))

variable {B : Type} [CommRing B] (f : Q →+* B)
def point (x : Fin 8 → B) (n : ℕ) : B := x (Fin.ofNat' 8 n)

theorem basis (x : Fin 8 → B) (i : Fin 8) :
    mon (point x) 8 (basisKey i) = x i := by
  fin_cases i <;> norm_num [point,mon,basisKey,Fin.ofNat']

theorem basis_small (i : Fin 8) : small 8 (basisKey i) = true := by
  fin_cases i <;> decide

theorem pair_small (i j : Fin 8) : small 8 (basisKey i + basisKey j) = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem raised (x : Fin 8 → B) (i : Fin 8) {e : ℕ} (he : e ≤ 3) :
    mon (point x) 8 (e*basisKey i) = x i ^ e := by
  induction e with
  | zero =>
    have z : ∀ n, mon (point x) n 0 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [mon,ih]
    rw [zero_mul,z,pow_zero]
  | succ e ih =>
    have sm : small 8 (e*basisKey i) = true := by
      have h : e ≤ 2 := by omega
      interval_cases e <;> fin_cases i <;> decide +kernel
    rw [Nat.succ_mul,mon_add _ _ _ _ sm (basis_small i),ih (by omega),basis,pow_succ]

def realMap : ℝ →+* B := (f.comp C).comp Complex.ofRealHom

theorem real_eq (h u : ℝ) (p : Form) : realMap f (p.read h u) = f (C (co p h u)) := rfl

variable (c : Cut) (h u : ℝ) (j : Fin 8)
  (earlier : ∀ i, i < j → f (X i) = 0)
local notation "τ" => total (realMap f) h u (point (f ∘ X))

include earlier in
theorem insert_total (m : Factor) (sm : small 8 m.key = true) (ts : List Term) (l : Sums) :
    τ (insertRow c j m ts l) =
      realMap f (m.coeff.read h u) * mon (point (f ∘ X)) 8 m.key *
        f (polynomial c h u ts) + τ l := by
  induction ts with
  | nil => simp [insertRow,polynomial]
  | cons t ts ih =>
    rw [insertRow,polynomial,map_add,map_mul,map_mul]
    split
    · rename_i lt
      rcases lt with v|v <;> simp [earlier _ v,ih]
    · rw [total_put,ih,pairKey,mon_add _ _ _ _ sm (pair_small _ _),
        mon_add _ _ _ _ (basis_small _) (basis_small _),basis,basis,Form.read,map_mul,
        real_eq f h u (atCut c t)]
      simp only [Function.comp_apply]
      ring

include earlier in
theorem all_total (zero : ∀ i, f (polynomial c h u (numerator i)) = 0)
    (w : List Factor) (sm : (w.all fun m => small 8 m.key) = true) (l : Sums) :
    τ (insertAll c j w l) = τ l := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rw [List.all_cons,Bool.and_eq_true] at sm
    rw [insertAll,insert_total f c h u j earlier m sm.1,zero,mul_zero,zero_add,ih sm.2]

theorem member {e : ℕ} {d : Form} {w : List Factor} (he : e ≤ 3)
    (check : checkPower c j e d w = true) (nz : d.read h u ≠ 0) :
    X j ^ e ∈ stage c h u j := by
  let f := Ideal.Quotient.mk (stage c h u j)
  have early (i) (hi : i < j) : f (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i,hi,rfl⟩))
  have z (i) : f (polynomial c h u (numerator i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i,rfl⟩))
  rw [checkPower,Bool.and_eq_true] at check
  have v := total_clear (realMap f) h u (point (f ∘ X)) check.2
  rw [all_total f c h u j early z w check.1,total_put,total,add_zero,
    raised _ _ he,Form.read,map_neg,neg_mul,neg_eq_zero] at v
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (X j ^ e) = 0
  rw [map_pow]
  exact ((isUnit_iff_ne_zero.mpr nz).map (realMap f)).mul_right_eq_zero.mp v

end
end Ericksen.AppendixJ.Ends
