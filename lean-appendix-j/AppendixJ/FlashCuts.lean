import AppendixJ.FlashCorrections
import AppendixJ.FlashFast
import AppendixJ.FlashCircuit

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def block0 (y : Axial.Y) : Axial.Y := ![y 0,0,0,0,0,y 5,0]
def block1 (y : Axial.Y) : Axial.Y := ![0,y 1,y 2,0,0,0,0]
def block2 (y : Axial.Y) : Axial.Y := ![0,0,0,y 3,y 4,0,y 6]

def slice01 (i : Fin 17) : Bag :=
  match i.val with
  | 2 => ⟨true,[(68719476736,⟨(.c 1), 0⟩)]⟩
  | 3 => ⟨true,[(1073741824,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩),
     (16777216,⟨(.c 1), 0⟩)]⟩
  | 5 => ⟨true,[(64,⟨(.add (.opp (.pow .h 5)) (.add (.mul (.c 2) (.pow .h 3)) (.opp .h))), 1⟩)]⟩
  | 6 => ⟨true,[(1073741824,⟨(.c 1), 0⟩)]⟩
  | 7 => ⟨true,[(16777216,⟨(.c 1), 0⟩)]⟩
  | 8 => ⟨true,[(64,⟨(.add (.pow .h 6) (.add (.opp (.mul (.c 2) (.pow .h 4))) (.pow .h 2))), 1⟩)]⟩
  | 13 => ⟨true,[(64,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def curve01 (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => slice01 i
  | _ => .empty
def face01 : Axial.Terms := Axial.source298.quadratic.take 0

def slice02 (i : Fin 17) : Bag :=
  match i.val with
  | 2 => ⟨true,[(68719476736,⟨(.c 1), 0⟩)]⟩
  | 3 => ⟨true,[(4096,⟨(.opp (.c 2)), 0⟩),
     (1,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩)]⟩
  | 5 => ⟨true,[(64,⟨(.add (.opp (.pow .h 5)) (.add (.mul (.c 2) (.pow .h 3)) (.opp .h))), 1⟩)]⟩
  | 8 => ⟨true,[(64,⟨(.add (.pow .h 6) (.add (.opp (.mul (.c 2) (.pow .h 4))) (.pow .h 2))), 1⟩)]⟩
  | 9 => ⟨true,[(262144,⟨(.c 1), 0⟩)]⟩
  | 10 => ⟨true,[(4096,⟨(.mul (.c 3) .h), 0⟩),
     (1,⟨(.c 1), 0⟩)]⟩
  | 11 => ⟨true,[(4096,⟨(.c 1), 0⟩)]⟩
  | 13 => ⟨true,[(64,⟨(.c 1), 0⟩)]⟩
  | 15 => ⟨true,[(1,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def curve02 (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => slice02 i
  | _ => .empty
def face02 : Axial.Terms := Axial.source298.quadratic.drop 2

def slice12 (i : Fin 17) : Bag :=
  match i.val with
  | 3 => ⟨true,[(1073741824,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩),
     (16777216,⟨(.c 1), 0⟩),
     (4096,⟨(.opp (.c 2)), 0⟩),
     (1,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩)]⟩
  | 6 => ⟨true,[(1073741824,⟨(.c 1), 0⟩)]⟩
  | 7 => ⟨true,[(16777216,⟨(.c 1), 0⟩)]⟩
  | 9 => ⟨true,[(262144,⟨(.c 1), 0⟩)]⟩
  | 10 => ⟨true,[(4096,⟨(.mul (.c 3) .h), 0⟩),
     (1,⟨(.c 1), 0⟩)]⟩
  | 11 => ⟨true,[(4096,⟨(.c 1), 0⟩)]⟩
  | 15 => ⟨true,[(1,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def curve12 (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => slice12 i
  | _ => .empty
def face12 : Axial.Terms := Axial.source298.quadratic.drop 2

def examine (z : Fin 17 → Coeffs) (v : Axial.Terms) : Bool :=
  (((extract z (expanded.sub (adjust (corrections 298))) 2).scale
    ⟨Axial.source298.scale,0⟩).add (target v)).check

end
end Ericksen.AppendixJ.Collision
