import AppendixJ.EndptCollect
import AppendixJ.PolarLayer

/-! On the collision locus the parameter a is complex. First extend the
bounded integer test to a single complex argument. Group terms by their
displacement monomials before checking the coefficients. -/
namespace Ericksen.AppendixJ.Axial
open Radix Ends
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem substitute {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : Form) (x : A) :
    f (p.read x 0) = p.read (f x) 0 := by
  induction p <;> simp [Form.read, *]

theorem spectral_zero {p : Form} (h : zeroTest p = true) (a : ℂ) :
    p.read a 0 = 0 := by
  have z : p.read (Polynomial.X : Polynomial ℝ) 0 = 0 := by
    apply Polynomial.funext
    intro x
    change Polynomial.evalRingHom x _ = Polynomial.evalRingHom x _
    rw [substitute,Polynomial.coe_evalRingHom,Polynomial.eval_X,vanishes h,Polynomial.eval_zero]
  have q := congrArg (Polynomial.aeval a : Polynomial ℝ →ₐ[ℝ] ℂ) z
  rw [map_zero] at q
  simpa using (substitute (Polynomial.aeval a : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom p Polynomial.X).symm.trans
    (by simpa using q)

abbrev Terms := List (ℕ × Form)

def read (a : ℂ) (v : ℕ → ℂ) : Terms → ℂ
  | [] => 0
  | (k,p)::t => p.read a 0 * v k + read a v t

def total (a : ℂ) (v : ℕ → ℂ) : Sums → ℂ
  | .nil => 0
  | .branch l k p r => p.read a 0 * v k + total a v l + total a v r

variable (a : ℂ) (v : ℕ → ℂ)

theorem place (k : ℕ) (p : Form) (t : Sums) :
    total a v (put k p t) = p.read a 0 * v k + total a v t := by
  induction t with
  | nil => simp [put,total]
  | branch l i w r hl hr =>
    by_cases e : k = i
    · subst i; simp [put,total,Form.read]; ring
    by_cases b : k < i <;> simp [put,total,hl,hr,e,b] <;> ring

theorem cleared {t : Sums} (h : clear t = true) : total a v t = 0 := by
  induction t with
  | nil => rfl
  | branch l i w r hl hr =>
    simp only [clear,Bool.and_eq_true] at h
    simp [total,spectral_zero h.1.1,hl h.1.2,hr h.2]

def enter (w : Form) : Terms → Sums → Sums
  | [], b => b
  | (k,p)::t, b => put k (w.mul p) (enter w t b)

theorem enter_read (w : Form) (t : Terms) (b : Sums) :
    total a v (enter w t b) = w.read a 0 * read a v t + total a v b := by
  induction t with
  | nil => simp [enter,read]
  | cons term t ih =>
    rcases term with ⟨k,p⟩
    rw [enter,place,ih,read,Form.read]
    ring

/-- The original ambient index and the free-coordinate multiplier
(0 means constant, 1 through 7 refer to 2,6,7,9,11,13,15 in order).
The scale clears the denominators of the row itself. -/
structure Column where
  row : Fin 700
  slot : Fin 8
  scale : Form
  second : Terms
  third : Terms
  fourth : Terms

abbrev Packet := List (Form × Column)
abbrev Part := Column → Terms

def collect (g : Part) : Packet → Sums → Sums
  | [], b => b
  | (w,r)::t,b => enter w (g r) (collect g t b)

def value (g : Part) : Packet → ℂ
  | [] => 0
  | (w,r)::t => w.read a 0 * read a v (g r) + value g t

theorem collect_read (g : Part) (p : Packet) (b : Sums) :
    total a v (collect g p b) = value a v g p + total a v b := by
  induction p with
  | nil => simp [collect,value]
  | cons term t ih =>
    rcases term with ⟨w,r⟩
    rw [collect,enter_read,ih,value,add_assoc]

def test (g : Part) (p : Packet) (answer : Terms) :=
  clear (collect g p (enter (.opp (.c 1)) answer .nil))

theorem checked {g : Part} {p : Packet} {answer : Terms} (h : test g p answer = true) :
    value a v g p = read a v answer := by
  have e := cleared a v h
  rw [collect_read,enter_read,total,Form.read,Form.read,Nat.cast_one] at e
  linear_combination e

end
end Ericksen.AppendixJ.Axial
