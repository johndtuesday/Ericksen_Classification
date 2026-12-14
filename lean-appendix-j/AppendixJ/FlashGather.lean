import AppendixJ.FlashWeight

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Minus.Sparse (mon small mon_add)
abbrev Vars := ℕ → ℂ
abbrev Data := List (ℕ × Ratio)

def val (a : ℂ) (y : Vars) : Data → ℂ
  | [] => 0
  | (k,r)::l => r.read a * mon y 17 k + val a y l

inductive Store where
  | nil
  | tip (l : Store) (k : ℕ) (r : Ratio) (u : Store)

open Store

def put (k : ℕ) (v : Ratio) : Store → Store
  | nil => tip nil k v nil
  | tip l i w r =>
    if k == i then tip l i (v.add w) r
    else if k < i then tip (put k v l) i w r else tip l i w (put k v r)

def total (a : ℂ) (y : Vars) : Store → ℂ
  | nil => 0
  | tip l k w r => w.read a * mon y 17 k + total a y l + total a y r

def load : Data → Store → Store
  | [], s => s
  | (k,w)::t, s => load t (put k w s)

def returnTerms : Store → Data → Data
  | nil, t => t
  | tip l k w r, t =>
    let b := returnTerms l (returnTerms r t)
    if zeroTest w.num then b else (k,w)::b

def collect (p : Data) := returnTerms (load p nil) []

def clear : Store → Bool
  | nil => true
  | tip l _ w r => zeroTest w.num && clear l && clear r

variable {a : ℂ} (h : Regular a) (y : Vars)
include h
theorem put_eq (k : ℕ) (w : Ratio) (s : Store) :
    total a y (put k w s) = w.read a * mon y 17 k + total a y s := by
  induction s with
  | nil => simp [put,total]
  | tip l i v r hl hr =>
    by_cases e : k = i
    · subst i; simp [put,total,Ratio.add_read h]; ring
    by_cases b : k < i <;> simp [put,total,e,b,hl,hr] <;> ring

theorem load_eq (p : Data) (s : Store) :
    total a y (load p s) = val a y p + total a y s := by
  induction p generalizing s with
  | nil => simp [val,load]
  | cons z p ih =>
    rcases z with ⟨k,w⟩
    rw [val,load,ih,put_eq h]; ring

omit h in
theorem ret_eq (s : Store) (p : Data) :
    val a y (returnTerms s p) = total a y s + val a y p := by
  induction s generalizing p with
  | nil => simp [total,returnTerms]
  | tip l k w r hl hr =>
    by_cases b : zeroTest w.num = true
    · simp only [returnTerms,b,↓reduceIte,hl,hr,total,Ratio.read,checked b]; ring
    · simp only [returnTerms,b,Bool.false_eq_true,↓reduceIte,val,hl,hr,total]; ring

theorem collect_eq (p : Data) : val a y (collect p) = val a y p := by
  rw [collect,ret_eq,load_eq h,total,val,add_zero,add_zero]
omit h in
theorem clear_eq {s : Store} (b : clear s = true) : total a y s = 0 := by
  induction s with
  | nil => rfl
  | tip l k w r hl hr =>
    simp only [clear,Bool.and_eq_true] at b
    simp [total,Ratio.read,checked b.1.1,hl b.1.2,hr b.2]
theorem zero_eq {p : Data} (b : clear (load p nil) = true) : val a y p = 0 := by
  simpa only [load_eq h,total,add_zero] using clear_eq (a:=a) y b

end
end Ericksen.AppendixJ.Collision
