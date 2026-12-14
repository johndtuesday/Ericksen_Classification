import AppendixJ.RadixBlocks
import AppendixJ.JetRestore

namespace Ericksen.AppendixJ.Radix
open Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- The three entries of the bracket in a given coordinate plane. -/
def bracketIndex (p : Fin 3) : Fin 3 → Fin 9 :=
  ![![0,1,2],![3,4,5],![6,7,8]] p

def flow {n : ℕ} (Y : Fin 3 → Fin n → Four) (p : Fin 3) (k : Fin n) : Four :=
  plus (plus (headMul (bracketIndex p 0) (Y 0 k))
      (headMul (bracketIndex p 1) (Y 1 k)))
    (headMul (bracketIndex p 2) (Y 2 k))

def stepY (x : Fin 9 → Four) (y : Fin 6 → Four) (i : Fin 3) (j : Fin 9) : Four :=
  plus (normalBlock x (labelIndex i j)) (symbolBlock (labelIndex i j) y)

def stepR (x : Fin 9 → Four) (y : Fin 6 → Four) (a : Fin 27) : Four :=
  let p := (pairAt a).1
  let k := (pairAt a).2
  let Y := stepY x y
  minus (minus (normalBlock (Y (left p)) (labelIndex (right p) k))
    (normalBlock (Y (right p)) (labelIndex (left p) k)))
    (times c1 (flow Y p k))

def curlStep (E : Fin 3 → Fin 6 → Four) (a : Fin 27) : Four :=
  let p := (pairAt a).1
  let k := (pairAt a).2
  minus (symbolBlock (labelIndex (left p) k) (E (right p)))
    (symbolBlock (labelIndex (right p) k) (E (left p)))

def lowStep (R : Fin 27 → Four) (E : Fin 3 → Fin 6 → Four) (i : Fin 11) : Four :=
  minus (times (.pow c1 2) (R (lowerIndex i))) (curlStep E (lowerIndex i))

/-- Equalize the powers before addition. The 11 lower equations
carry four powers and the 45 residual equations carry six. -/
def assemble (x : Fin 9 → Four) (y : Fin 6 → Four) (t : Fin 2 → Four) : Fin 56 → Four :=
  let Y := stepY x y
  let R := stepR x y
  let E := backBlock R (fun i => times (.pow c1 2) (t i))
  let B := fun i => stepR (fun j => times (.pow c1 2) (Y i j)) (E i)
  let C := fun i j => times (.pow c1 2) (flow E i j)
  Fin.append (lowStep R E) (lastBlock B C)

def unitInput (k i : Fin 17) := inject (if i = k then .c 1 else .c 0)
def raw (k : Fin 17) : Fin 56 → Four :=
  assemble (fun i => unitInput k (Fin.castAdd 2 (Fin.castAdd 6 i)))
    (fun i => unitInput k (Fin.castAdd 2 (Fin.natAdd 9 i)))
    (fun i => unitInput k (Fin.natAdd 15 i))

def multiplicity : Fin 56 → ℕ :=
  Fin.append (fun _ : Fin 11 => 4) (fun _ : Fin 45 => 6)

end
end Ericksen.AppendixJ.Radix
