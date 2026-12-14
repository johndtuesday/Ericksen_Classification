import AppendixJ.UnmixExpr

/-! Constructor recursors keep the cost of reducing a large comparison
manageable. The equations below identify the evaluator with the
polynomial and rational arithmetic proved in the preceding modules. -/
namespace Ericksen.AppendixJ.Unmixed.Check
open Minus.Sparse
open Exact (Poly size size_eq emit emit_eq gather gather_eq)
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

def checkPair (p q : Form) : Bool :=
  let t := (convertForm (.sub p q)).num
  size t < 64 && balanced (gather (emit t) .empty)

theorem sound {a r : ℂ} (good : Regular a r) (z : V) (p q : Form)
    (test : checkPair p q = true) : interpret a r z p = interpret a r z q := by
  rw [interpret_eq,interpret_eq]
  apply compare_sound good
  simpa only [checkPair,size_eq,emit_eq,gather_eq,convert_eq,compareForms,Poly.test] using test

end
end Ericksen.AppendixJ.Unmixed.Check
