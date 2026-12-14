import Ericksen.CyclicQuotientFirstJet
import Ericksen.CyclicCompatibilityTransfer
import Ericksen.DifferentialHigherRows
import Ericksen.DifferentialLowerDebts

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- The relabeled determining fields act as real derivations when evaluated
on the original real-coefficient reconstruction polynomials. -/
def cyclicRealDerivative (d : V) (i : Fin 3) : Derivation ℝ (StateRing ⧸ paperIdeal d) (StateRing ⧸ paperIdeal d) :=
  (paperFrameDerivative d (Spectrum.nextIndex i)).restrictScalars ℝ

/-- A positively ordered bracket polynomial evaluates to its stored bracket slot. -/
theorem ordered_bracket_polynomial (p k : Fin 3) :
    bracketPoly (lo p) (hi p) k=X (into17 (into15 (idx p k))) := by
  rw [bracket_polynomial_slots]
  fin_cases p <;> rfl

/-- At every nonzero simple real spectrum the cyclic quotient readings form
an intrinsic moving-frame jet in the entire compatibility coordinate ring. -/
theorem cyclic_differential_frame (d : V) (sp : Spectrum d) :
    DifferentialFrameJet (d ∘ Spectrum.nextIndex) (cycleQuotientState d) (cyclicRealDerivative d) := by
  constructor
  · intro i k
    have eq:=cyclic_bracket_coordinate_law d sp i k
    unfold cyclicCoordinateLaw at eq
    change _=aeval _ (MvPolynomial.map (algebraMap ℝ ℂ) _) at eq
    simpa only [aeval_map_algebraMap,circuit,into17,Fin.append_left,lowField,into15,aeval_rename] using eq
  · intro p z
    have eq:=cycle_quotient_commutator d (lo p) (hi p) z
    simpa only [Derivation.commutator_apply,ordered_bracket_polynomial,map_X,aeval_X] using eq
  · intro j
    obtain ⟨_,q,t⟩:=cycle_state_blocks (fun i=>paperFrameDerivative d i) (quotientBracketReadings d)
    change cycleStateJets _ _ (tIndex j) = _
    rw [t]
    dsimp only [algebraJet,cycleSecondJets]
    exact congrArg (paperFrameDerivative d _) (q _).symm

/-- Every coordinate equation and every retained seed required for cyclic
reconstruction holds before restricting either force or twist coordinates. -/
theorem cyclic_reconstruction_laws (d : V) (sp : Spectrum d) : CyclicReconstructionLaws d := by
  let h:=cyclic_differential_frame d sp
  have sp':=cyclic_spectrum sp
  constructor
  · intro i k _
    unfold cyclicCoordinateLaw
    change _=aeval _ (MvPolynomial.map (algebraMap ℝ ℂ) _)
    rw [aeval_map_algebraMap]
    exact differential_frame_evolution sp' h i k
  · intro j
    change aeval _ (MvPolynomial.map (algebraMap ℝ ℂ) _)=0
    rw [aeval_map_algebraMap]
    exact differential_lower_debt sp' h _
  · intro j
    change aeval _ (MvPolynomial.map (algebraMap ℝ ℂ) _)=0
    rw [aeval_map_algebraMap]
    exact differential_third_debt sp' h _

/-- Cyclic relabeling preserves the original fully prolonged compatibility
ideal on all complex points of a nonzero simple spectrum. -/
theorem cyclic_ambient_compatibility {d : V} (sp : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) :
    cycleComplexState hx ∈ zeroLocus (paperIdeal (d ∘ Spectrum.nextIndex)) :=
  cycle_preserves_complex_compatibility (cyclic_reconstruction_laws d sp) hx

end
end Ericksen.Plane
