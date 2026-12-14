import Ericksen.CyclicFirstBracketJet
import Ericksen.CyclicSecondBracketJet
import Ericksen.CyclicThirdBracketJet
import Ericksen.CyclicPivotEquations
import Mathlib.RingTheory.MvPolynomial.Tower

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- All 27 completed first-jet readings commute with cyclic relabeling in
every commutative real algebra at a nonzero simple spectrum. -/
theorem cyclic_bracket_jet (d : V) (sp : Spectrum d) {A : Type*} [CommRing A] [Algebra ℝ A]
    (b : Fin 9 → A) (q : Fin 6 → A) (i : Fin 3) (j : Fin 9) : cyclicBracketJetLaw d b q i j := by
  fin_cases i
  · exact cyclic_first_bracket_jet d sp b q j
  · exact cyclic_second_bracket_jet d sp b q j
  · exact cyclic_third_bracket_jet d sp b q j

/-- The spectrum after a cyclic relabeling still has three nonzero, pairwise distinct entries. -/
theorem cyclic_spectrum {d : V} (s : Spectrum d) : Spectrum (d ∘ Spectrum.nextIndex) :=
  ⟨s.unit1,s.unit2,s.unit0,s.gap12,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp s.gap01)),
    sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp s.gap02))⟩

/-- Coordinates of the original full radical quotient, viewed as its universal point. -/
def paperCoordinates (d : V) (k : Fin 17) : StateRing ⧸ paperIdeal d :=
  Ideal.Quotient.mk (paperIdeal d) (X k)

/-- Original coordinate derivations satisfy the published real polynomial
circuit at the universal quotient point. -/
theorem paper_coordinate_evolution (d : V) (i : Fin 3) (k : Fin 17) :
    paperFrameDerivative d i (paperCoordinates d k) =
      aeval (paperCoordinates d) (circuit d (geometricRhs d) i k) := by
  have q : (aeval (paperCoordinates d) : StateRing →ₐ[ℂ] _) = Ideal.Quotient.mkₐ ℂ (paperIdeal d) := by
    ext a; simp [paperCoordinates]
  change Ideal.Quotient.mk _ (complexCircuitDerivative d i (X k))=_
  simp only [complexCircuitDerivative,mkDerivation_X]
  rw [←aeval_map_algebraMap ℂ (paperCoordinates d),q]
  rfl

/-- The original quotient bracket entries differentiate to the sparse full
first jet; no nonzero state coordinate is required. -/
theorem quotient_first_jet (d : V) (sp : Spectrum d) (i : Fin 3) (j : Fin 9) :
    paperFrameDerivative d i (quotientBracketReadings d j) =
      bracketJetValue d (quotientBracketReadings d) (fun a=>paperCoordinates d (into17 (qIndex a))) i j :=
  (paper_coordinate_evolution d i (into17 (into15 j))).trans (bracket_jet_value_correct d sp _ i j)

/-- All six newly chosen free readings equal the signed original reconstructed jet entries. -/
theorem cyclic_quotient_q (d : V) (sp : Spectrum d) :
    cycleFirstJets (fun i=>paperFrameDerivative d i) (quotientBracketReadings d) =
      cycleStoredQ d (quotientBracketReadings d) (fun a=>paperCoordinates d (into17 (qIndex a))) := by
  rw [cycle_stored_q_entries,cycle_first_jets_explicit]
  simp only [map_neg,quotient_first_jet d sp]

/-- All 27 first coordinate laws hold on the entire radical cone. -/
theorem cyclic_bracket_coordinate_law (d : V) (sp : Spectrum d) (i : Fin 3) (j : Fin 9) :
    cyclicCoordinateLaw d i (into17 (into15 j)) := by
  let b:=quotientBracketReadings d
  let q:=fun a=>paperCoordinates d (into17 (qIndex a))
  let D:=paperFrameDerivative d
  obtain ⟨br,qv,_⟩:=cycle_state_blocks (fun i=>D i) b
  have move : D (Spectrum.nextIndex i) (cycleBracketReadings b j) =
      cycleBracketReadings (bracketJetValue d b q (Spectrum.nextIndex i)) j := by
    apply (map_cycle_brackets (D (Spectrum.nextIndex i)).toLinearMap.toAddMonoidHom b j).trans
    exact congrFun (congrArg cycleBracketReadings (funext (quotient_first_jet d sp (Spectrum.nextIndex i)))) j
  unfold cyclicCoordinateLaw
  rw [show (MvPolynomial.map Complex.ofRealHom _) = MvPolynomial.map (algebraMap ℝ ℂ) _ from rfl,
    aeval_map_algebraMap,bracket_jet_value_correct _ (cyclic_spectrum sp)]
  change D _ (cycleStateJets _ b (into17 (into15 j)))=bracketJetValue _ _ _ i j
  rw [br,move]
  apply (cyclic_bracket_jet d sp b q i j).trans
  congr 1
  · exact (funext br).symm
  · exact ((funext qv).trans (cyclic_quotient_q d sp)).symm

end
end Ericksen.Plane
