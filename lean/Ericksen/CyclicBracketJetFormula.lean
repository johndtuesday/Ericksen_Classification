import Ericksen.CyclicBracketReadings
import Ericksen.ExpandedCentralRows
import Mathlib.Tactic.Module

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The full first-jet polynomial in independent bracket and q readings,
using the proved sparse quadratic expansion of the particular solution. -/
def bracketJetValue (d : V) (b : Fin 9 → A) (q : Fin 6 → A) (i : Fin 3) (j : Fin 9) : A :=
  expandedFirst d b (idx i j) + row (nRow (ratio d) (idx i j)) q

/-- The new q values read from the signed cyclic first jet in the original label chart. -/
def cycleStoredQ (d : V) (b : Fin 9 → A) (q : Fin 6 → A) (a : Fin 6) : A :=
  let ij:=unpack (m:=3) (n:=9) (qSlot a)
  cycleBracketReadings (bracketJetValue d b q (Spectrum.nextIndex ij.1)) ij.2

/-- In the old label order, the six new free first readings are three
positive and three negative entries of the completed original jet. -/
theorem cycle_stored_q_entries (d : V) (b : Fin 9 → A) (q : Fin 6 → A) :
    cycleStoredQ d b q = ![bracketJetValue d b q 2 8,bracketJetValue d b q 0 7,
      bracketJetValue d b q 0 8,-bracketJetValue d b q 0 0,
      -bracketJetValue d b q 0 4,-bracketJetValue d b q 0 3] := by
  funext j
  fin_cases j <;> rfl

/-- At simple spectrum the sparse first jet is exactly the original circuit polynomial. -/
theorem bracket_jet_value_correct (d : V) (sp : Spectrum d) (s : Fin 17 → A) (i : Fin 3) (j : Fin 9) :
    aeval s (circuit d (geometricRhs d) i (into17 (into15 j))) =
      bracketJetValue d (fun k=>s (into17 (into15 k))) (fun k=>s (into17 (qIndex k))) i j := by
  simp only [circuit,into17,Fin.append_left,lowField,into15,aeval_rename,fibre_y_correct,
    fibreY,expanded_first_correct d sp,bracketJetValue]
  rfl

/-- The effect on each first-jet reading of relabeling before or after reconstruction. -/
def cyclicBracketJetLaw (d : V) (b : Fin 9 → A) (q : Fin 6 → A) (i : Fin 3) (j : Fin 9) : Prop :=
  cycleBracketReadings (bracketJetValue d b q (Spectrum.nextIndex i)) j =
    bracketJetValue (d ∘ Spectrum.nextIndex) (cycleBracketReadings b) (cycleStoredQ d b q) i j

end
end Ericksen.Plane
