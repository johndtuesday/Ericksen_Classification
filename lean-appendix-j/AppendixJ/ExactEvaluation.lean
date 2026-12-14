import AppendixJ.ExactExpression

/-! Constructor recursors keep the cost of reducing a large comparison
manageable. The equations below identify the evaluator with the
polynomial and rational arithmetic proved in the preceding modules. -/
namespace Ericksen.AppendixJ.Exact
open Minus.Sparse
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
noncomputable section
local notation "V" => Fin 17 → ℂ

def interpret (a r : ℂ) (z : V) : Form → ℂ :=
  Form.rec (motive := fun _ => ℂ) (fun n => if n = 0 then 0 else if n = 1 then 1 else n)
    a r (fun i => z ⟨i%17,Nat.mod_lt _ (by decide)⟩) (fun k => (k.atPoint a r)⁻¹)
    (fun _ t => -t) (fun _ _ p q => p+q) (fun _ _ p q => p-q)
    (fun _ _ p q => p*q) (fun _ n p => p^n)

theorem interpret_eq (a r : ℂ) (z : V) (p : Form) : interpret a r z p = p.run a r z := by
  induction p <;> simp_all [interpret,Form.run]

def convertForm : Form → Frac :=
  Form.rec (motive := fun _ => Frac) (fun n => ⟨.lit n,{}⟩) ⟨.var 0,{}⟩ ⟨.var 1,{}⟩
    (fun i => ⟨.var (i%17+2),{}⟩) (fun k => ⟨.lit 1,k.den⟩)
    (fun _ t => t.neg) (fun _ _ p q => p.add q) (fun _ _ p q => p.add q.neg)
    (fun _ _ p q => p.mul q) (fun _ n p => p.raise n)

theorem convert_eq (p : Form) : convertForm p = p.clear := by
  induction p <;> simp_all [convertForm,Form.clear]

def size : Poly → ℕ :=
  Poly.rec (motive := fun _ => ℕ) (fun _ => 0) (fun _ => 1)
    (fun _ _ i j => max i j) (fun _ _ i j => i+j)

theorem size_eq (p : Poly) : size p = p.degree := by
  induction p <;> simp_all [size,Poly.degree]

def multiplyBy (i : ℕ) (v : ℤ) : Terms → Terms → Terms :=
  List.rec (motive := fun _ => Terms → Terms) id
    (fun j _ f t => (i+j.1,v*j.2)::f t)

theorem multiplyBy_eq (i : ℕ) (v : ℤ) (p q : Terms) :
    multiplyBy i v p q = crossOne i v p q := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨j,w⟩
    change (i+j,v*w)::multiplyBy i v t q = _
    rw [ih,crossOne]

def multiply : Terms → Terms → Terms :=
  List.rec (motive := fun _ => Terms → Terms) (fun _ => [])
    (fun i _ f q => multiplyBy i.1 i.2 q (f q))

theorem multiply_eq (p q : Terms) : multiply p q = cross p q := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨j,w⟩
    change multiplyBy j w q (multiply t q) = _
    rw [ih,multiplyBy_eq,cross]

def emit : Poly → Terms :=
  Poly.rec (motive := fun _ => Terms) (fun c => if c == 0 then [] else [(0,c)])
    (fun i => [(64^i,1)]) (fun _ _ i j => i ++ j) (fun _ _ i j => multiply i j)

theorem emit_eq (p : Poly) : emit p = p.expand := by
  induction p <;> simp_all [emit,Poly.expand,multiply_eq]

def insertTerm (i : ℕ) (v : ℤ) : Ledger → Ledger :=
  Ledger.rec (motive := fun _ => Ledger) (.node .empty i v .empty)
    (fun l k c r ll rr => if i == k then .node l k (v+c) r else
      if i < k then .node ll k c r else .node l k c rr)

theorem insert_eq (i : ℕ) (v : ℤ) (d : Ledger) : insertTerm i v d = record i v d := by
  induction d <;> simp_all [insertTerm,record]

def gather : Terms → Ledger → Ledger :=
  List.rec (motive := fun _ => Ledger → Ledger) id
    (fun j _ f t => f (insertTerm j.1 j.2 t))

theorem gather_eq (p : Terms) (d : Ledger) : gather p d = collect p d := by
  induction p generalizing d with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨j,w⟩
    change gather t (insertTerm j w d) = _
    rw [ih,insert_eq,collect]

def checkPair (p q : Form) : Bool :=
  let t := (convertForm (.sub p q)).num
  size t < 64 && balanced (gather (emit t) .empty)

theorem sound {a r : ℂ} (good : Regular a r) (z : V) (p q : Form)
    (test : checkPair p q = true) : interpret a r z p = interpret a r z q := by
  rw [interpret_eq,interpret_eq]
  apply compare_sound good
  simpa only [checkPair,size_eq,emit_eq,gather_eq,convert_eq,compareForms,Poly.test] using test

end
end Ericksen.AppendixJ.Exact
