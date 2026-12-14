import AppendixJ.EndptCollect
import AppendixJ.SectionLayouts
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
One ten-dimensional plane is used throughout. A term keeps the
original two coordinate labels until the cut has been chosen.
-/
namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix Minus.Sparse
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
local notation "Q" => MvPolynomial (Fin 8) ℂ

inductive Cut where
  | first | second | third | gap
  deriving DecidableEq

def layout : Cut → NormalSection 5 8
  | .first => endpointFirst
  | .second => endpointSecond
  | .third => endpointThird
  | .gap => endpointGap

def slot : Cut → Fin 17 → Fin 8
  | .first => ![0,0,5,0,7,0,1,0,0,2,0,3,0,4,5,6,7]
  | .second => ![0,0,0,7,1,0,1,0,0,2,0,3,0,4,5,6,7]
  | .third => ![0,0,3,0,7,0,1,0,0,2,0,3,0,4,5,6,7]
  | .gap => ![0,0,7,1,0,0,1,0,0,2,0,3,0,4,5,6,7]

def sign (c : Cut) (i : Fin 17) : ℤ :=
  if (c = .first ∧ i = 4) ∨ (c = .second ∧ i = 6) ∨
      (c = .third ∧ (i = 2 ∨ i = 4)) then -1 else 1

def freeIndex (i : Fin 17) : Prop :=
  i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 9 ∨ i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16

theorem free_read (c : Cut) (i : Fin 8) :
    slot c ((layout c).slots.free i) = i ∧ sign c ((layout c).slots.free i) = 1 := by
  cases c <;> fin_cases i <;> decide

structure Term where
  i : Fin 17
  j : Fin 17
  coeff : Form

def signed (c : Cut) (t : Term) : Form :=
  if sign c t.i * sign c t.j = 1 then t.coeff else t.coeff.opp

def atCut (c : Cut) (t : Term) : Form :=
  if c = .gap then freeze (signed c t) else signed c t

def restrict (c : Cut) (y : Fin 8 → ℂ) (i : Fin 17) : ℂ := sign c i * y (slot c i)

def value (h u : ℝ) (y : Fin 17 → ℂ) : List Term → ℂ
  | [] => 0
  | t :: ts => (t.coeff.read h u : ℝ) * y t.i * y t.j + value h u y ts

def co (p : Form) (h u : ℝ) : ℂ := ↑(p.read h u)

def polynomial (c : Cut) (h u : ℝ) : List Term → Q
  | [] => 0
  | t :: ts => C (co (atCut c t) h u) * X (slot c t.i) * X (slot c t.j) +
      polynomial c h u ts

theorem sign_pair (c : Cut) (t : Term) :
    sign c t.i * sign c t.j = 1 ∨ sign c t.i * sign c t.j = -1 := by
  unfold sign
  split <;> split <;> norm_num

theorem co_at (c : Cut) (h u : ℝ) (gap : c = .gap → h = 2) (t : Term) :
    co (atCut c t) h u = (↑(t.coeff.read h u : ℝ) : ℂ) * sign c t.i * sign c t.j := by
  have e : (atCut c t).read h u = (signed c t).read h u := by
    unfold atCut
    split
    · rename_i eq; rw [freeze_read,gap eq]
    rfl
  rw [co,e,mul_assoc,← Int.cast_mul]
  rcases sign_pair c t with a | a <;> simp [signed,a,Form.read]

theorem evaluate (c : Cut) (h u : ℝ) (gap : c = .gap → h = 2) (y : Fin 8 → ℂ)
    (ts : List Term) :
    value h u (restrict c y) ts = eval y (polynomial c h u ts) := by
  induction ts with
  | nil => simp [value,polynomial]
  | cons t ts ih =>
    rw [value,polynomial,map_add,map_mul,map_mul,eval_C,eval_X,eval_X,co_at _ _ _ gap,ih]
    simp only [restrict]
    ring

theorem quadratic (c : Cut) (h u : ℝ) (ts : List Term) :
    (polynomial c h u ts).IsHomogeneous 2 := by
  induction ts with
  | nil => exact isHomogeneous_zero _ ℂ _
  | cons t ts ih =>
    exact ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _) |>.mul
      (isHomogeneous_X ℂ _)).add ih

end
end Ericksen.AppendixJ.Ends
