import AppendixJ.FlashCorrections
import AppendixJ.FlashFast

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-! The axes on the collision plane. The quadratic bend vanishes on
both axes. Only the first requires a nonzero third displacement. -/

def xDir (i : Fin 17) : Bag :=
  match i.val with
  | 2 => ⟨true,[(68719476736,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def tDir (i : Fin 17) : Bag :=
  match i.val with
  | 3 => ⟨true,[(1,⟨(.add (.mul (.c 2) (.pow .h 5)) (.opp (.mul (.c 2) (.pow .h 3)))), 1⟩)]⟩
  | 7 => ⟨true,[(1,⟨(.add (.mul (.c 2) (.pow .h 5)) (.opp (.mul (.c 2) (.pow .h 3)))), 1⟩)]⟩
  | 10 => ⟨true,[(1,⟨(.add (.opp (.mul (.c 2) (.pow .h 6))) (.mul (.c 2) (.pow .h 4))), 1⟩)]⟩
  | 11 => ⟨true,[(1,⟨(.add (.opp (.mul (.c 2) (.pow .h 5))) (.mul (.c 2) (.pow .h 3))), 1⟩)]⟩
  | 15 => ⟨true,[(1,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def third (i : Fin 17) : Bag :=
  match i.val with
  | 3 => ⟨true,[(206158430208,⟨(.add (.mul (.c 2) (.pow .h 11)) (.add (.opp (.mul (.c 4) (.pow .h 9))) (.mul (.c 2) (.pow .h 7)))), 2⟩)]⟩
  | 10 => ⟨true,[(206158430208,⟨(.add (.opp (.mul (.c 2) (.pow .h 12))) (.add (.mul (.c 4) (.pow .h 10)) (.opp (.mul (.c 2) (.pow .h 8))))), 2⟩)]⟩
  | 12 => ⟨true,[(206158430208,⟨(.add (.opp (.mul (.c 2) (.pow .h 11))) (.add (.mul (.c 4) (.pow .h 9)) (.opp (.mul (.c 2) (.pow .h 7))))), 2⟩)]⟩
  | 14 => ⟨true,[(206158430208,⟨(.add (.opp (.mul (.c 2) (.pow .h 12))) (.add (.mul (.c 4) (.pow .h 10)) (.opp (.mul (.c 2) (.pow .h 8))))), 2⟩)]⟩
  | _ => .empty

def alongX (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => xDir i
  | 3 => third i
  | _ => .empty

def alongT (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => tDir i
  | _ => .empty

def agrees (z : Fin 17 → Coeffs) (d : ℕ) (e : Expr) (r : Axial.Source) (v : Axial.Terms) : Bool :=
  (((extract z e d).scale ⟨r.scale,0⟩).add (target v)).check

def edge (b : Bool) (v : Axial.Terms) : Axial.Terms :=
  (v.filter fun z => if b then z.1 == 4 else z.1 == 0).map
    fun z => (if b then 274877906944 else 4, z.2)

def cube (r : Axial.Source) := agrees onCurve 3 (corrected r.index) r r.cubic
def xTest (r : Axial.Source) := agrees alongX 4 (corrected r.index) r (edge true r.axesValues)
def tTest (r : Axial.Source) := agrees alongT 4 (corrected r.index) r (edge false r.axesValues)

def vanishes (z : Fin 17 → Coeffs) (i : Fin 7) (n : ℕ) := (extract z (field i) n).check
def through (z : Fin 17 → Coeffs) (i : Fin 7) (n : ℕ) :=
  (List.range n).all (fun j => vanishes z i j)

end
end Ericksen.AppendixJ.ArcJet

