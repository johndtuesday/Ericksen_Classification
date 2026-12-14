import AppendixJ.MinusSparse

/-!
A small polynomial checker for second variations in J.7.3. The variables
are the central angle, the scale parameter r, and the seventeen entries
of a direction. The total degree bound makes addition of the packed
exponents exact. Coefficients are integers throughout.
-/
namespace Ericksen.AppendixJ.Exact
open Minus.Sparse
set_option maxHeartbeats 3400000
set_option maxRecDepth 11000

inductive Poly where
  | lit (c : ℤ)
  | var (i : ℕ)
  | add (p q : Poly)
  | mul (p q : Poly)

def Poly.run (x : ℕ → ℂ) : Poly → ℂ
  | .lit c => c
  | .var i => if i < 19 then x (18-i) else 1
  | .add p q => p.run x + q.run x
  | .mul p q => p.run x * q.run x

def Poly.degree : Poly → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree

def below : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, b, i => i % 64 ≤ b ∧ below n b (i/64)

theorem relax {n i b c : ℕ} (h : below n b i) (l : b ≤ c) : below n c i := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [below] at h ⊢
    exact ⟨le_trans h.1 l,ih h.2⟩

theorem zero_below (n b : ℕ) : below n b 0 := by
  induction n <;> simp [below, *]

theorem zero_mon (x : ℕ → ℂ) (n) : mon x n 0 = 1 := by
  induction n <;> simp [mon, *]

theorem one_digit (n i : ℕ) (x : ℕ → ℂ) :
    below n 1 (64^i) ∧ mon x n (64^i) = if i < n then x (n-1-i) else 1 := by
  induction n generalizing i with
  | zero => simp [mon,below]
  | succ n ih =>
    cases i with
    | zero => simp [mon,below,zero_below,zero_mon]
    | succ i =>
      simp [mon,below,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 64),ih i,Nat.sub_sub]
      rw [Nat.add_comm i 1]

theorem combine {n i j b c : ℕ} (x : ℕ → ℂ) (h : below n b i) (k : below n c j)
    (l : b+c < 64) :
    below n (b+c) (i+j) ∧ mon x n (i+j) = mon x n i * mon x n j := by
  induction n generalizing i j with
  | zero => simp [below,mon]
  | succ n ih =>
    rw [below] at h k
    have d : (i+j)/64 = i/64+j/64 := by omega
    have m : (i+j)%64 = i%64+j%64 := by omega
    obtain ⟨bd,e⟩ := ih h.2 k.2
    rw [below,mon,mon,mon,d,m,pow_add,e]
    exact ⟨⟨by omega,bd⟩,by ring⟩

def crossOne (i : ℕ) (v : ℤ) : Terms → Terms → Terms
  | [], t => t
  | (j,w)::q, t => (i+j,v*w) :: crossOne i v q t

def cross : Terms → Terms → Terms
  | [], _ => []
  | (i,v)::p, q => crossOne i v q (cross p q)

def limited (b : ℕ) (t : Terms) := ∀ e ∈ t, below 19 b e.1

theorem expandOne {b c i : ℕ} {v : ℤ} {q t : Terms} (x : ℕ → ℂ)
    (h : below 19 b i) (k : limited c q) (l : limited (b+c) t) (low : b+c < 64) :
    limited (b+c) (crossOne i v q t) ∧ value 19 x (crossOne i v q t) =
    (v:ℂ)*mon x 19 i*value 19 x q + value 19 x t := by
  induction q with
  | nil => simp [value,crossOne,l]
  | cons a q ih =>
    rcases a with ⟨j,w⟩
    obtain ⟨bd,e⟩ := combine x h (k (j,w) (by simp)) low
    obtain ⟨bq,f⟩ := ih (fun a m => k a (List.mem_cons_of_mem _ m))
    rw [crossOne]
    constructor
    · intro u v
      rcases List.mem_cons.mp v with rfl|m
      · exact bd
      · exact bq _ m
    · rw [value,f,value,e,Int.cast_mul]
      ring

theorem expandCross {b c : ℕ} {p q : Terms} (x : ℕ → ℂ)
    (h : limited b p) (k : limited c q) (low : b+c < 64) :
    limited (b+c) (cross p q) ∧
    value 19 x (cross p q) = value 19 x p*value 19 x q := by
  induction p with
  | nil => simp [limited,value,cross]
  | cons a p ih =>
    rcases a with ⟨i,v⟩
    obtain ⟨bd,e⟩ := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    obtain ⟨bl,f⟩ := expandOne (v:=v) x (h (i,v) (by simp)) k bd low
    rw [cross]
    refine ⟨bl,?_⟩
    rw [f,value,e,add_mul]

def Poly.expand : Poly → Terms
  | .lit c => if c == 0 then [] else [(0,c)]
  | .var i => [(64^i,1)]
  | .add p q => p.expand ++ q.expand
  | .mul p q => cross p.expand q.expand

theorem append_value (x : ℕ → ℂ) (p q : Terms) :
    value 19 x (p++q) = value 19 x p + value 19 x q := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rcases a with ⟨i,v⟩
    simp only [List.cons_append,value,ih,add_assoc]

theorem expansion (x : ℕ → ℂ) (p : Poly) (low : p.degree < 64) :
    limited p.degree p.expand ∧ value 19 x p.expand = p.run x := by
  induction p with
  | lit c =>
    by_cases h : c = 0 <;> simp [Poly.expand,h,limited,zero_below,value,zero_mon,Poly.run]
  | var i =>
    obtain ⟨h,e⟩ := one_digit 19 i x
    simp [Poly.expand,limited,value,Poly.run,Poly.degree,h,e]
  | add p q ih jh =>
    simp only [Poly.degree] at low
    obtain ⟨b,e⟩ := ih (by omega)
    obtain ⟨c,f⟩ := jh (by omega)
    rw [Poly.expand,append_value,e,f]
    refine ⟨?_,rfl⟩
    intro u v
    rcases List.mem_append.mp v with m|m
    · exact relax (b u m) (le_max_left _ _)
    · exact relax (c u m) (le_max_right _ _)
  | mul p q ih jh =>
    simp only [Poly.degree] at low
    obtain ⟨b,e⟩ := ih (by omega)
    obtain ⟨c,f⟩ := jh (by omega)
    obtain ⟨l,r⟩ := expandCross x b c low
    exact ⟨l,r.trans (congrArg₂ (· * ·) e f)⟩

def collect : Terms → Ledger → Ledger
  | [], d => d
  | (i,c)::t, d => collect t (record i c d)

theorem collection (x : ℕ → ℂ) (p : Terms) (d : Ledger) :
    total 19 x (collect p d) = value 19 x p + total 19 x d := by
  induction p generalizing d with
  | nil => simp [collect,value]
  | cons a p ih =>
    rcases a with ⟨i,c⟩
    rw [collect,ih,record_total,value]
    ring

def Poly.test (p : Poly) := p.degree < 64 && balanced (collect p.expand .empty)

theorem checked (x : ℕ → ℂ) {p : Poly} (h : p.test = true) : p.run x = 0 := by
  obtain ⟨b,e⟩ := Bool.and_eq_true _ _ |>.mp h
  have l := balanced_total 19 x _ e
  rwa [collection,(expansion x p (of_decide_eq_true b)).2,total,add_zero] at l

end Ericksen.AppendixJ.Exact
