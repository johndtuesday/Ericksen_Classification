import AppendixJ.ArcsRapid
import AppendixJ.FlashSyntax

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-! Intermediate Taylor coefficients can be reused in several spatial
derivatives. A step carries its expression and a proof of what it evaluates.
A replacement at a single degree is allowed only after the old and new
coefficients have been compared in the seven independent variables. -/
structure Step where
  expr : Expr
  coeff : Coeffs
  valid : ∀ {a : ℂ} {v : Vars} {w : Axial.Path}, Regular a →
    (∀ i, Represents a v (onCurve i) (w i)) →
    Represents a v coeff (aeval w (expr.realize a))

namespace Step
def original (e : Expr) : Step :=
  ⟨e,Short.run onCurve e,fun h y => Short.sound h y e⟩

def x (i : Fin 17) : Step := ⟨.x i,onCurve i,by
  intro a v w h y
  rw [Expr.realize,aeval_X]
  exact y i⟩

def zero : Step := original .zero

def add (p q : Step) : Step :=
  ⟨.add p.expr q.expr,fun n => (q.coeff n).add (p.coeff n),by
    intro a v w h y n
    rw [Expr.realize,map_add,Polynomial.coeff_add]
    rw [add_comm]
    exact (q.valid h y n).add (p.valid h y n)⟩

def mul (p q : Step) : Step :=
  ⟨.mul p.expr q.expr,fun n => Short.sum p.coeff q.coeff n (n+1),by
    intro a v w h y
    rw [Expr.realize,map_mul]
    exact Short.times (p.valid h y) (q.valid h y)⟩

def scale (c : Ratio) (p : Step) : Step :=
  ⟨.scale c p.expr,fun n => ⟨(p.coeff n).ok,Fast.byScale c (p.coeff n).data⟩,by
    intro a v w h y n
    rw [Expr.realize,map_smul,Polynomial.coeff_smul,smul_eq_mul]
    simpa only [Fast.byScale_eq,Bag.scale] using (p.valid h y n).scale c⟩

def sub (p q : Step) : Step := .add p (.scale negOne q)

def wrap (p : Step) : Step := ⟨.save p.expr,p.coeff,by
  intro a v w h y
  rw [Expr.realize]
  exact p.valid h y⟩

def save (p : Step) : Step :=
  ⟨.save p.expr,fun n => ⟨(p.coeff n).ok,Fast.clean (p.coeff n).data⟩,by
    intro a v w h y n
    simpa only [Fast.clean_eq,Bag.trim,Expr.realize] using (p.valid h y n).trim h⟩

def agrees (p : Step) (n : ℕ) (d : Data) :=
  cleared ((p.coeff n).add ((Bag.mk true d).scale negOne))

theorem replace_ok (p : Step) (n : ℕ) (d : Data) (ok : agrees p n d = true)
    {v : Vars} {w : Axial.Path} (h : Regular a)
    (y : ∀ i, Represents a v (onCurve i) (w i)) :
    Bag.Gives a v ⟨true,d⟩ ((aeval w (p.expr.realize a)).coeff n) := by
  have z : Bag.Gives a v ⟨true,d⟩ ((Bag.mk true d).read a v) := fun _ => rfl
  have e := Bag.Gives.zero h ((p.valid h y n).add (z.scale negOne)) (cleared_check ok)
  rw [negOne_read,neg_one_mul,← sub_eq_add_neg] at e
  exact fun _ => (sub_eq_zero.mp e).symm

abbrev Table := List (ℕ × Data)
def verify (p : Step) (l : Table) := l.all fun i => p.agrees i.1 i.2

def useTable (p : Step) (n : ℕ) : Table → Bag
  | [] => p.coeff n
  | (k,d)::l => if n = k then ⟨true,d⟩ else useTable p n l

def supply (p : Step) (l : Table) (ok : p.verify l = true) : Step :=
  ⟨p.expr,fun n => p.useTable n l,by
    intro a v w h y n
    dsimp only
    induction l with
    | nil => exact p.valid h y n
    | cons t l ih =>
      rcases t with ⟨k,d⟩
      simp only [verify,List.all_cons,Bool.and_eq_true] at ok
      rw [useTable]
      split
      · subst n; exact replace_ok p k d ok.1 h y
      · exact ih ok.2⟩

theorem lhs {p q : Bool} (h : (p && q) = true) : p = true := ((Bool.and_eq_true _ _).mp h).1
theorem rhs {p q : Bool} (h : (p && q) = true) : q = true := ((Bool.and_eq_true _ _).mp h).2

end Step

end
end Ericksen.AppendixJ.Contact
