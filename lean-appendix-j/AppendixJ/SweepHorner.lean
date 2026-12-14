import AppendixJ.BalanceMatrixOn
import Mathlib.LinearAlgebra.Matrix.Block

namespace Ericksen.AppendixJ.Sweep
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Dense integer coefficients, in increasing order. Keeping the
calculation over the polynomial ring allows a row multiplier to have
roots at some specializations. -/
abbrev Coeff := List ℤ

def value {R : Type} [CommRing R] (x : R) : Coeff → R
  | [] => 0
  | a::f => a + x * value x f

def plus : Coeff → Coeff → Coeff
  | [], g => g
  | f, [] => f
  | a::f, b::g => (a+b)::plus f g

def times (f g : Coeff) : Coeff :=
  match f with
  | [] => []
  | a::r => plus (g.map (a * ·)) (0::times r g)

def dot : {n : ℕ} → (Fin n → Coeff) → (Fin n → Coeff) → Coeff
  | 0, _, _ => []
  | _+1, f, g => plus (times (f 0) (g 0)) (dot (f ∘ Fin.succ) (g ∘ Fin.succ))

def agreesWith (f g : Coeff) : Bool :=
  (plus f (g.map (- ·))).all (· == 0)

variable {R : Type} [CommRing R] (x : R)

theorem plus_value (f g : Coeff) : value x (plus f g) = value x f + value x g := by
  induction f generalizing g with
  | nil => simp [plus,value]
  | cons a f ih =>
    cases g with
    | nil => simp [plus,value]
    | cons b g => rw [plus,value,value,value,ih,Int.cast_add]; ring

theorem scale_value (c : ℤ) (g : Coeff) :
    value x (g.map (c * ·)) = c * value x g := by
  induction g with
  | nil => simp [value]
  | cons a g ih => rw [List.map_cons,value,value,ih,Int.cast_mul]; ring

theorem times_value (f g : Coeff) : value x (times f g) = value x f * value x g := by
  induction f with
  | nil => simp [times,value]
  | cons a f ih => rw [times,plus_value,scale_value,value,value,ih,Int.cast_zero]; ring

theorem dot_value {n : ℕ} (f g : Fin n → Coeff) :
    value x (dot f g) = ∑ i, value x (f i) * value x (g i) := by
  induction n with
  | zero => simp [dot,value]
  | succ n ih =>
    rw [dot,plus_value,times_value,ih,Fin.sum_univ_succ]
    rfl

theorem all_zero (f : Coeff) (h : f.all (· == 0) = true) : value x f = 0 := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [value,h.1,ih h.2]

theorem agrees_value (f g : Coeff) (h : agreesWith f g) : value x f = value x g := by
  have q := all_zero x _ (show (plus f (g.map (- ·))).all (· == 0) = true from h)
  have z : value x (g.map (- ·)) = -value x g := by
    simpa using scale_value x (-1) g
  rw [plus_value,z,← sub_eq_add_neg] at q
  exact sub_eq_zero.mp q

end
end Ericksen.AppendixJ.Sweep
