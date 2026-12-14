import AppendixJ.CertifiedNormals

/-!
Finite polynomial sums for J.7.3. A natural number records exponents
in base 64. The check on *each factor* below rules out carries in
products. This is an exact calculation in an arbitrary commutative
ring. Neither evaluation at numerical spectra nor a degree estimate
for the final identity is needed.
-/
namespace Ericksen.AppendixJ.Minus.Sparse
set_option maxHeartbeats 2400000
variable {B : Type} [CommRing B]

abbrev Terms := List (ℕ × ℤ)

def mon (x : ℕ → B) : ℕ → ℕ → B
  | 0, _ => 1
  | n+1, k => x n ^ (k % 64) * mon x n (k / 64)

def small : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, k => k%64 < 32 && small n (k/64)

theorem mon_add (x : ℕ → B) (n k l : ℕ)
    (a : small n k = true) (b : small n l = true) :
    mon x n (k+l) = mon x n k * mon x n l := by
  induction n generalizing k l with
  | zero => simp [mon]
  | succ n ih =>
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at a b
    have div : (k+l)/64 = k/64+l/64 := by omega
    have md : (k+l)%64 = k%64+l%64 := by omega
    rw [mon,mon,mon,md,div,pow_add,ih _ _ a.2 b.2]
    ring

def value (n : ℕ) (x : ℕ → B) : Terms → B
  | [] => 0
  | (k,c)::s => (c:B) * mon x n k + value n x s

def safe (n : ℕ) (p : Terms) := p.all fun t => small n t.1

/-- No balancing or ordering property of this tree is required.
Every insertion preserves its value, including at a repeated key. -/
inductive Ledger where
  | empty
  | node (left : Ledger) (key : ℕ) (weight : ℤ) (right : Ledger)

open Ledger
def record (i : ℕ) (v : ℤ) : Ledger → Ledger
  | empty => node empty i v empty
  | node l k c r =>
    if i == k then node l k (v+c) r
    else if i < k then node (record i v l) k c r
    else node l k c (record i v r)

def total (n : ℕ) (x : ℕ → B) : Ledger → B
  | empty => 0
  | node l k c r => (c:B) * mon x n k + total n x l + total n x r

def balanced : Ledger → Bool
  | empty => true
  | node l _ c r => c == 0 && balanced l && balanced r

theorem record_total (n : ℕ) (x : ℕ → B) (i : ℕ) (v : ℤ) (d : Ledger) :
    total n x (record i v d) = (v:B)*mon x n i + total n x d := by
  induction d with
  | empty => simp [record,total]
  | node l k c r hl hr =>
    by_cases h : i = k
    · subst k; simp [record,total]; ring
    by_cases u : i < k <;> simp [record,h,u,total,hl,hr] <;> ring

theorem balanced_total (n : ℕ) (x : ℕ → B) (d : Ledger) (h : balanced d = true) :
    total n x d = 0 := by
  induction d with
  | empty => rfl
  | node l k c r hl hr =>
    simp only [balanced,Bool.and_eq_true,beq_iff_eq] at h
    simp [total,h.1.1,hl h.1.2,hr h.2]

def timesOne (i : ℕ) (v : ℤ) : Terms → Ledger → Ledger
  | [], d => d
  | (k,c)::p, d => timesOne i v p (record (i+k) (v*c) d)

def times : Terms → Terms → Ledger → Ledger
  | [], _, d => d
  | (i,v)::q, p, d => times q p (timesOne i v p d)

theorem one_total (n : ℕ) (x : ℕ → B) {i : ℕ} (v : ℤ) {p : Terms}
    (d : Ledger) (h : small n i = true) (hp : safe n p = true) :
    total n x (timesOne i v p d) = (v:B) * mon x n i * value n x p + total n x d := by
  induction p generalizing d with
  | nil => simp [value,timesOne]
  | cons t p ih =>
    rcases t with ⟨k,c⟩
    simp only [safe,List.all_cons,Bool.and_eq_true] at hp
    rw [value,timesOne,ih _ hp.2,record_total,mon_add _ _ _ _ h hp.1,Int.cast_mul]
    ring

theorem times_total (n : ℕ) (x : ℕ → B) {q p : Terms} (d : Ledger)
    (hq : safe n q = true) (hp : safe n p = true) :
    total n x (times q p d) = value n x q * value n x p + total n x d := by
  induction q generalizing d with
  | nil => simp [value,times]
  | cons t q ih =>
    rcases t with ⟨i,v⟩
    simp only [safe,List.all_cons,Bool.and_eq_true] at hq
    rw [value,times,ih _ hq.2,one_total _ _ _ _ hq.1 hp]
    ring

abbrev Products := List (Terms × Terms)

def accumulate : Products → Ledger → Ledger
  | [], d => d
  | (p,q)::rest, d => accumulate rest (times p q d)

def valid (n : ℕ) (t : Products) := t.all fun u => safe n u.1 && safe n u.2

def sum (n : ℕ) (x : ℕ → B) : Products → B
  | [] => 0
  | (p,q)::t => value n x p * value n x q + sum n x t

theorem accumulate_total (n : ℕ) (x : ℕ → B) {t : Products} (d : Ledger)
    (h : valid n t = true) :
    total n x (accumulate t d) = sum n x t + total n x d := by
  induction t generalizing d with
  | nil => simp [sum,accumulate]
  | cons pair t ih =>
    rcases pair with ⟨p,q⟩
    simp only [valid,List.all_cons,Bool.and_eq_true] at h
    rw [sum,accumulate,ih _ h.2,times_total _ _ _ h.1.1 h.1.2]
    ring

def check (n : ℕ) (t : Products) := valid n t && balanced (accumulate t empty)

theorem identity (n : ℕ) (x : ℕ → B) {t : Products} (h : check n t = true) :
    sum n x t = 0 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  have h' := balanced_total n x _ b
  rwa [accumulate_total n x _ a,total,add_zero] at h'

end Ericksen.AppendixJ.Minus.Sparse
