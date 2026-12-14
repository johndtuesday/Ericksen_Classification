import AppendixJ.FlashTables

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Replay of the seven pivot equations and the cylinder rows.
Only `vel` is used in the formal spatial derivative. -/
def brackets (i : Fin 9) : Expr := .x (Fin.castAdd 2 (Fin.castAdd 6 i))
def gradients (i : Fin 6) : Expr := .x (Fin.castAdd 2 (Fin.natAdd 9 i))
def last (i : Fin 2) : Expr := .x (Fin.natAdd 15 i)
def first (i : Fin 3) (j : Fin 9) : Expr :=
  .save (.add (part brackets (labelIndex i j)) (symb (labelIndex i j) gradients))

def bracket (p k : Fin 3) := brackets (finProdFinEquiv (p,k))
def cross {n : ℕ} (v : Fin 3 → Fin n → Expr) (p : Fin 3) (k : Fin n) :=
  Expr.save (.add (.add (.mul (bracket p 0) (v 0 k)) (.mul (bracket p 1) (v 1 k)))
    (.mul (bracket p 2) (v 2 k)))

def force (j : Fin 27) : Expr :=
  let p := (pairAt j).1
  let k := (pairAt j).2
  .save (.sub (.sub
    (pair brackets (first (left p)) (labelIndex (right p) k))
    (pair brackets (first (right p)) (labelIndex (left p) k)))
    (cross first p k))

def middle (i : Fin 3) (j : Fin 6) := Expr.save (recover force last i j)
def preliminary (i : Fin 3) := Fin.append (Fin.append (first i) (middle i)) (fun _ : Fin 2 => Expr.zero)
def upper (i : Fin 3) (j : Fin 27) := Expr.save (derive (preliminary i) (force j))
def finalField (i : Fin 3) (j : Fin 2) := Expr.save (endField upper (cross middle) i j)
def vel (i : Fin 3) := Fin.append (Fin.append (first i) (middle i)) (finalField i)
def spatialStep (i : Fin 3) (p : Expr) := Expr.save (derive (vel i) p)

def lowerPart (j : Fin 11) : Expr :=
  let z := lowerIndex j
  let i := left (pairAt z).1
  let k := right (pairAt z).1
  let m := (pairAt z).2
  .save (.sub (force z) (.sub (symb (labelIndex i m) (middle k))
    (symb (labelIndex k m) (middle i))))
def tests : Fin 56 → Expr :=
  Fin.append lowerPart (fun i => .save (compat upper (cross middle) i))
def initial (i : Fin 52) := tests (seedIndex i)
def comm (n : Fin 6) : Expr :=
  let z := (finProdFinEquiv (m := 3) (n := 2)).symm n
  let i := left z.1
  let j := right z.1
  .save (.sub (.sub (spatialStep i (finalField j z.2))
    (spatialStep j (finalField i z.2))) (cross finalField z.1 z.2))
def derived {n : ℕ} (v : Fin n → Expr) (i : Fin (n*3)) :=
  let z := (finProdFinEquiv (m := n) (n := 3)).symm i
  spatialStep z.2 (v z.1)
def nextRows : Fin 162 → Expr := Fin.append comm (derived initial)
def short : Fin 214 → Expr := Fin.append initial nextRows
def equation : Fin 700 → Expr := Fin.append short (derived nextRows)

end
end Ericksen.AppendixJ.Collision
