import AppendixJ.MinusSparse
import AppendixJ.RadixGapData

/-!
In the endpoint calculations we keep the two spectral variables separate
from the eight displacement coordinates. At a given monomial in the latter
we have a bivariate identity. The same bounded integer test as in the
endpoint elimination checks it for all real spectra.
-/
namespace Ericksen.AppendixJ.Ends
open Radix Minus.Sparse
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

def zeroTest (p : Form) : Bool :=
  decide (p.mass < (2^160 : ℕ)) && decide (p.degree < 64) &&
    decide (p.read (2^160 : ℤ) ((2^160 : ℤ)^64) = 0)

theorem vanishes {p : Form} (z : zeroTest p = true) (h u : ℝ) :
    p.read h u = 0 := by
  simp only [zeroTest,Bool.and_eq_true,decide_eq_true_eq] at z
  apply p.bound.unique (2^160) 64 _ z.1.2 _ h u
  · simpa using z.1.1
  · rw [← Form.cast,z.2,Int.cast_zero]

inductive Sums where
  | nil
  | branch (l : Sums) (key : ℕ) (weight : Form) (r : Sums)

open Sums

def put (k : ℕ) (p : Form) : Sums → Sums
  | nil => branch nil k p nil
  | branch l i w r =>
    if k == i then branch l i (p.add w) r
    else if k < i then branch (put k p l) i w r
    else branch l i w (put k p r)

def clear : Sums → Bool
  | nil => true
  | branch l _ w r => zeroTest w && clear l && clear r

variable {B : Type} [CommRing B] (f : ℝ →+* B) (h u : ℝ) (x : ℕ → B)

def total : Sums → B
  | nil => 0
  | branch l k w r => f (w.read h u) * mon x 8 k + total l + total r

theorem total_put (k : ℕ) (p : Form) (t : Sums) :
    total f h u x (put k p t) = f (p.read h u)*mon x 8 k + total f h u x t := by
  induction t with
  | nil => simp [put,total]
  | branch l i w r hl hr =>
    by_cases e : k = i
    · subst i; simp [put,total,Form.read]; ring
    by_cases a : k < i <;> simp [put,total,hl,hr,e,a] <;> ring

theorem total_clear {t : Sums} (ht : clear t = true) : total f h u x t = 0 := by
  induction t with
  | nil => rfl
  | branch l i w r hl hr =>
    simp only [clear,Bool.and_eq_true] at ht
    simp [total,vanishes ht.1.1,hl ht.1.2,hr ht.2]

/-- Only the fourth certificate is restricted to the line h = 2. -/
def freeze : Form → Form
  | .c n => .c n
  | .h => .c 2
  | .u => .u
  | .opp g => .opp (freeze g)
  | .add g b => .add (freeze g) (freeze b)
  | .sub g b => .sub (freeze g) (freeze b)
  | .mul g b => .mul (freeze g) (freeze b)
  | .pow g n => .pow (freeze g) n

theorem freeze_read (w : Form) : (freeze w).read h u = w.read 2 u := by
  induction w <;> simp [freeze,Form.read, *]

end Ericksen.AppendixJ.Ends
