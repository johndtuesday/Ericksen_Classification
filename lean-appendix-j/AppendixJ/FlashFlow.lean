import AppendixJ.FlashArithmetic

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! An expression for a polynomial on the ambient frame space. Spatial
differentiation acts on all seventeen coordinates before substitution. -/
abbrev P := Section.Poly 17
abbrev Direction := Fin 17 → P

inductive Expr where
 | x (i : Fin 17)
 | zero
 | add (p q : Expr)
 | mul (p q : Expr)
 | scale (w : Ratio) (p : Expr)
 | save (p : Expr)

def negOne : Ratio := ⟨.opp (.c 1),0⟩
theorem negOne_read (a : ℂ) : negOne.read a = -1 := by simp [negOne,Ratio.read,Form.read]
abbrev Expr.sub (p q : Expr) : Expr := .add p (.scale negOne q)

def Expr.realize (a : ℂ) : Expr → P
  | .x i => X i
  | .zero => 0
  | .add p q => p.realize a + q.realize a
  | .mul p q => p.realize a * q.realize a
  | .scale w p => w.read a • p.realize a
  | .save p => p.realize a

theorem Expr.sub_realize (a : ℂ) (p q : Expr) :
    (p.sub q).realize a = p.realize a - q.realize a := by
  simp only [Expr.sub,Expr.realize,negOne_read,neg_one_smul,sub_eq_add_neg]

def derive (v : Fin 17 → Expr) : Expr → Expr :=
  Expr.rec (motive := fun _ => Expr) v .zero (fun _ _ r s => .add r s)
    (fun p q r s => .add (.mul p s) (.mul q r))
    (fun w _ r => .scale w r) (fun _ r => .save r)

theorem derivative {a : ℂ} {v : Fin 17 → Expr} (D : Derivation ℂ P P)
    (hv : ∀ i, (v i).realize a = D (X i)) (e : Expr) :
    (derive v e).realize a = D (e.realize a) := by
  induction e with
  | x i => exact hv i
  | zero => exact (map_zero D).symm
  | add p q ih jh =>
    change (derive v p).realize a + (derive v q).realize a = D (_+_)
    rw [map_add,ih,jh]
  | mul p q ih jh =>
    change p.realize a * (derive v q).realize a + q.realize a * (derive v p).realize a =
      D (p.realize a * q.realize a)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,jh]
  | scale w p ih =>
    change w.read a • (derive v p).realize a = D (w.read a • p.realize a)
    rw [Normal.dsmul,ih]
  | save p ih => exact ih

abbrev Coeffs := ℕ → Bag
def conv (p q : Coeffs) (n : ℕ) : ℕ → Bag
  | 0 => Bag.empty
  | i+1 => (conv p q n i).add ((p i).mul (q (n-i)))

def Represents (a : ℂ) (y : Vars) (p : Coeffs) (z : Polynomial ℂ) :=
  ∀ n, Bag.Gives a y (p n) (z.coeff n)

variable {a : ℂ} {y : Vars} {p q : Coeffs} {z t : Polynomial ℂ}

theorem convolution (hp : Represents a y p z) (hq : Represents a y q t) :
    Represents a y (fun n => conv p q n (n+1)) (z*t) := by
  intro n
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  suffices ∀ k, Bag.Gives a y (conv p q n k)
      (∑ i ∈ Finset.range k, z.coeff i * t.coeff (n-i)) from this (n+1)
  intro k
  induction k with
  | zero => simpa [conv] using Bag.gives_empty (a:=a) (y:=y)
  | succ k ih =>
    rw [Finset.sum_range_succ,conv]
    exact ih.add ((hp k).mul (hq _))

def extract (x : Fin 17 → Coeffs) : Expr → Coeffs :=
  Expr.rec (motive := fun _ => Coeffs) x (fun _ => Bag.empty)
    (fun _ _ p q n => (p n).add (q n))
    (fun _ _ p q n => conv p q n (n+1))
    (fun w _ p n => (p n).scale w)
    (fun _ p n => (p n).trim)

theorem extract_eq (h : Regular a) {x : Fin 17 → Coeffs} {w : Axial.Path}
    (hx : ∀ i, Represents a y (x i) (w i)) (e : Expr) :
    Represents a y (extract x e) (aeval w (e.realize a)) := by
  induction e with
  | x i => rw [Expr.realize,aeval_X]; exact hx i
  | zero => intro n; rw [Expr.realize,map_zero,Polynomial.coeff_zero]; exact Bag.gives_empty
  | add p q ih jh =>
    intro n
    rw [Expr.realize,map_add,Polynomial.coeff_add]
    exact (ih n).add (jh n)
  | mul p q ih jh =>
    rw [Expr.realize,map_mul]
    exact convolution ih jh
  | scale c p ih =>
    intro n
    rw [Expr.realize,map_smul,Polynomial.coeff_smul,smul_eq_mul]
    exact (ih n).scale c
  | save p ih => exact fun n => (ih n).trim h

end
end Ericksen.AppendixJ.Collision
