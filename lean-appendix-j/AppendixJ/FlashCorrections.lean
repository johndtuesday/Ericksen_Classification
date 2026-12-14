import AppendixJ.FlashPaths

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def corrections : ℕ → List (Fin 7 × Ratio)
  | 44 => [(3,⟨(.add (.mul (.c 4) (.pow .h 6)) (.add (.opp (.mul (.c 8) (.pow .h 4))) (.mul (.c 4) (.pow .h 2)))), 1⟩)]
  | 56 => [(5,⟨(.add (.mul (.c 2) (.pow .h 7)) (.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 2) (.pow .h 3)))), 1⟩),
      (3,⟨(.add (.opp (.pow .h 2)) (.c 1)), 0⟩)]
  | 57 => [(5,⟨(.opp .h), 0⟩),
      (3,⟨(.mul (.c 4) (.pow .h 2)), 0⟩)]
  | 80 => [(0,⟨(.mul (.c 12) .h), 0⟩),
      (1,⟨(.opp (.mul (.c 5) .h)), 0⟩),
      (2,⟨(.c 2), 0⟩)]
  | 113 => [(0,⟨(.mul (.c 4) (.pow .h 2)), 0⟩),
      (1,⟨(.opp (.mul (.c 17) (.pow .h 2))), 0⟩),
      (6,⟨(.mul (.c 3) (.pow .h 2)), 0⟩),
      (2,⟨(.opp (.mul (.c 7) .h)), 0⟩),
      (4,⟨(.opp (.mul (.c 4) (.pow .h 2))), 0⟩)]
  | 178 => [(5,⟨(.add (.opp (.mul (.c 2) (.pow .h 5))) (.mul (.c 2) (.pow .h 3))), 1⟩),
      (3,⟨(.c 4), 0⟩)]
  | 298 => [(0,⟨(.mul (.c 40) .h), 0⟩),
      (1,⟨(.opp .h), 0⟩),
      (6,⟨(.opp (.mul (.c 5) .h)), 0⟩),
      (2,⟨(.c 8), 0⟩)]
  | 592 => [(5,⟨(.add (.opp (.mul (.c 14) (.pow .h 5))) (.mul (.c 14) (.pow .h 3))), 1⟩),
      (3,⟨(.c 18), 0⟩)]
  | _ => []

def corrected (i : Fin 700) := (equation i).sub (adjust (corrections i.val))

def noLinear (r : Axial.Source) : Bool :=
  (extract start (corrected r.index) 0).check && (extract start (corrected r.index) 1).check

def onTwo (r : Axial.Source) : Bool := quadratic (corrected r.index) r
def onThree (r : Axial.Source) : Bool := restricted (corrected r.index) r

def planePivot (i : Fin 7) : Bool :=
  (extract onPlane (field i) 0).check && (extract onPlane (field i) 1).check &&
    (extract onPlane (field i) 2).check
def linePivot (i : Fin 7) : Bool :=
  (extract onLine (field i) 0).check && (extract onLine (field i) 1).check

end
end Ericksen.AppendixJ.Collision
