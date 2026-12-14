import AppendixJ.ArcsShort
import AppendixJ.ArcsPaths

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Y)
abbrev Mask := Fin 7 → Bool
def restrictTo (m : Mask) (y : Y) : Y := fun i => if m i then y i else 0

def survives (m : Mask) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, k => (m (Fin.ofNat' 7 n) || k % 64 == 0) && survives m n (k / 64)

def keep (m : Mask) (k : ℕ) := survives m 7 k

theorem mon_restrict (m : Mask) (y : Y) (k : ℕ) :
    Axial.monomial (restrictTo m y) k = if keep m k then Axial.monomial y k else 0 := by
  unfold Axial.monomial keep
  suffices ∀ n k, Minus.Sparse.mon (fun i => restrictTo m y (Fin.ofNat' 7 i)) n k =
      if survives m n k then Minus.Sparse.mon (fun i => y (Fin.ofNat' 7 i)) n k else 0 from this 7 k
  intro n k
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Minus.Sparse.mon,Minus.Sparse.mon,ih,survives]
    by_cases h : k % 64 = 0
    · simp [restrictTo,h]
    cases e : m (Fin.ofNat' 7 n) <;> cases q : survives m n (k / 64) <;>
      simp only [restrictTo,e,h,q,beq_iff_eq,decide_eq_false_iff_not,zero_pow h] <;> simp [h]

def prune (m : Mask) (x : Bag) : Bag := ⟨x.ok,x.data.filter fun z => keep m z.1⟩
def clipped (m : Mask) (z : Fin 17 → Coeffs) (i : Fin 17) (n : ℕ) := prune m (z i n)
def cutTerms (m : Mask) (t : Axial.Terms) : Axial.Terms := t.filter fun z => keep m z.1

theorem prune_val (m : Mask) (y : Y) (v : Data) :
    val a (freeVars y) (v.filter fun z => keep m z.1) =
      val a (freeVars (restrictTo m y)) v := by
  induction v with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨i,w⟩
    cases e : keep m i <;> simp [List.filter_cons,e,val,free_monomial,mon_restrict,ih]

theorem clip_ok (m : Mask) (a : ℂ) (y : Y) (i : Fin 17) :
    Represents a (freeVars y) (clipped m onCurve i)
      (shift a (curvePath a (restrictTo m y)) i) := by
  intro d h
  rw [Bag.read,clipped,prune,prune_val]
  exact curve_ok a (restrictTo m y) i d h

theorem cut_read (m : Mask) (y : Y) (t : Axial.Terms) :
    Axial.read a (Axial.monomial y) (cutTerms m t) =
      Axial.read a (Axial.monomial (restrictTo m y)) t := by
  unfold cutTerms
  induction t with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨i,w⟩
    cases e : keep m i <;> simp [List.filter_cons,e,Axial.read,mon_restrict,ih]

end
end Ericksen.AppendixJ.ArcJet
