import AppendixJ.FlashSystem

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

def coord (i : ℕ) : Bag := ⟨true,[(64^(16-i),w1)]⟩

def center (i : Fin 17) : Bag :=
  if i = 0 then ⟨true,[(0,⟨.h,0⟩)]⟩
  else if i = 1 then ⟨true,[(0,w1)]⟩
  else if i = 9 then ⟨true,[(0,⟨.opp .h,0⟩)]⟩ else .empty

def start (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => if i = 0 ∨ i = 1 ∨ i = 4 then .empty else coord i.val
  | _ => .empty

def field (i : Fin 7) := short (Plus.seven i)
def adjust : List (Fin 7 × Ratio) → Expr
  | [] => .zero
  | (i,k)::l => .add (.scale k (field i)) (adjust l)

end
end Ericksen.AppendixJ.Collision
