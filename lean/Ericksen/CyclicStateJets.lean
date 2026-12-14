import Ericksen.CyclicBracketReadings
import Ericksen.DifferentialStateEvaluation

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

variable {A : Type*} [AddCommGroup A]

/-- The six first derivatives in the cyclic frame, selected at the published q pivots. -/
def cycleFirstJets (D : Fin 3 → A → A) (v : Fin 9 → A) (j : Fin 6) : A :=
  let ij := unpack (m:=3) (n:=9) (qSlot j)
  D (Spectrum.nextIndex ij.1) (cycleBracketReadings v ij.2)

/-- The two selected derivatives of the new q readings at the published tau pivots. -/
def cycleSecondJets (D : Fin 3 → A → A) (v : Fin 9 → A) (j : Fin 2) : A :=
  let ij := unpack (m:=3) (n:=6) (tSlot j)
  D (Spectrum.nextIndex ij.1) (cycleFirstJets D v ij.2)

/-- All seventeen cyclic coordinates from bracket readings and directional differentiation. -/
def cycleStateJets (D : Fin 3 → A → A) (v : Fin 9 → A) : Fin 17 → A :=
  Fin.append (Fin.append (cycleBracketReadings v) (cycleFirstJets D v)) (cycleSecondJets D v)

/-- The three blocks agree separately with the reordered brackets and the two derivative levels. -/
theorem cycle_state_blocks (D : Fin 3 → A → A) (v : Fin 9 → A) :
    (∀ j,cycleStateJets D v (into17 (into15 j))=cycleBracketReadings v j) ∧
    (∀ j,cycleStateJets D v (into17 (qIndex j))=cycleFirstJets D v j) ∧
    (∀ j,cycleStateJets D v (tIndex j)=cycleSecondJets D v j) := by
  simp [cycleStateJets,into17,into15,qIndex,tIndex]

/-- In original directions the six cyclic q coordinates differentiate signed
bracket slots. This identity is valid before imposing any force equations. -/
theorem cycle_first_jets_explicit (D : Fin 3 → A → A) (v : Fin 9 → A) :
    cycleFirstJets D v = ![D 2 (v 8),D 0 (v 7),D 0 (v 8),D 0 (-v 0),D 0 (-v 4),D 0 (-v 3)] := by
  funext j
  fin_cases j <;> rfl

/-- The two cyclic tau coordinates are ordered second derivatives in the original frame. -/
theorem cycle_second_jets_explicit (D : Fin 3 → A → A) (v : Fin 9 → A) :
    cycleSecondJets D v = ![D 0 (D 2 (v 8)),D 0 (D 0 (-v 4))] := by
  funext j
  fin_cases j <;> rfl

/-- The coordinate classes of the nine original bracket readings. -/
def quotientBracketReadings (d : V) (j : Fin 9) : StateRing ⧸ paperIdeal d :=
  Ideal.Quotient.mk (paperIdeal d) (X (into17 (into15 j)))

/-- The relabeled state as regular functions on the full original radical cone. -/
def cycleQuotientState (d : V) : Fin 17 → StateRing ⧸ paperIdeal d :=
  cycleStateJets (fun i=>paperFrameDerivative d i) (quotientBracketReadings d)

/-- Evaluation of regular functions at any compatible complex point, including singular points. -/
def paperPointEvaluation {d : V} {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) :
    (StateRing ⧸ paperIdeal d) →+* ℂ :=
  Ideal.Quotient.lift (paperIdeal d) (eval x) (fun p hp=>hx p hp)

/-- The candidate cyclic point obtained by evaluating all seventeen quotient coordinates. -/
def cycleComplexState {d : V} {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) : Fin 17 → ℂ :=
  paperPointEvaluation hx ∘ cycleQuotientState d

/-- In a complex cyclic state, bracket entries are the signed permutations of
the original readings, regardless of the eight free derivative coordinates. -/
theorem cycle_complex_brackets {d : V} {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) :
   (fun j=>cycleComplexState hx (into17 (into15 j))) =
     cycleBracketReadings (fun j=>x (into17 (into15 j))) := by
  have mk (j : Fin 9) : paperPointEvaluation hx (quotientBracketReadings d j)=x (into17 (into15 j)) := by
    change eval x (X _) = _
    simp
  funext j
  change paperPointEvaluation hx (cycleStateJets _ _ (into17 (into15 j)))=_
  rw [(cycle_state_blocks ..).1]
  exact (map_cycle_brackets (paperPointEvaluation hx).toAddMonoidHom (quotientBracketReadings d) j).trans
    (congrFun (congrArg cycleBracketReadings (funext mk)) j)

end
end Ericksen.Plane
