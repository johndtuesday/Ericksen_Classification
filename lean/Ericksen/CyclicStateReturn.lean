import Ericksen.CyclicCoordinatePullback

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- The q coordinate classes are directional derivatives of the bracket
classes at the original six pivots, also on a singular component. -/
theorem quotient_q_from_brackets (d : V) (a : Fin 6) :
    let ij:=unpack (m:=3) (n:=9) (qSlot a)
    paperFrameDerivative d ij.1 (quotientBracketReadings d ij.2)=paperCoordinates d (into17 (qIndex a)) := by
  dsimp only
  rw [show quotientBracketReadings d _=paperCoordinates d _ from rfl,paper_coordinate_evolution,
    bracket_pivot_polynomial,aeval_X]

/-- The tau coordinate classes are directional derivatives of q at the original two pivots. -/
theorem quotient_tau_from_q (d : V) (a : Fin 2) :
    let ij:=unpack (m:=3) (n:=6) (tSlot a)
    paperFrameDerivative d ij.1 (paperCoordinates d (into17 (qIndex ij.2)))=paperCoordinates d (tIndex a) := by
  dsimp only
  rw [paper_coordinate_evolution,second_pivot_polynomial,aeval_X]

/-- After three changes of label, pullback returns each of the six free
first derivatives with its original direction. -/
theorem three_pullbacks_q (d : V) (sp : Spectrum d) (a : Fin 6) :
    threeCyclicPullbacks d sp (paperCoordinates _ (into17 (qIndex a)))=paperCoordinates d (into17 (qIndex a)) := by
  rw [←quotient_q_from_brackets _ a,three_pullbacks_derivative,three_pullbacks_brackets,quotient_q_from_brackets]

/-- All seventeen coordinate classes, including the two higher derivatives,
return after three cyclic changes at nonzero simple spectrum. -/
theorem three_pullbacks_coordinates (d : V) (sp : Spectrum d) (k : Fin 17) :
    threeCyclicPullbacks d sp (paperCoordinates _ k)=paperCoordinates d k := by
  induction k using @Fin.addCases 15 2 with
  | right a =>
    change threeCyclicPullbacks d sp (paperCoordinates _ (tIndex a))=paperCoordinates d (tIndex a)
    rw [←quotient_tau_from_q _ a,three_pullbacks_derivative,three_pullbacks_q,quotient_tau_from_q]
  | left a =>
    induction a using @Fin.addCases 9 6 with
    | left j => exact three_pullbacks_brackets d sp j
    | right j => exact three_pullbacks_q d sp j

/-- Specialization along the cyclic map agrees with the quotient pullback for every regular function. -/
theorem cyclic_quotient_specializes {d : V} (sp : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) (P : StateRing ⧸ paperIdeal (d ∘ Spectrum.nextIndex)) :
    paperPointEvaluation (cyclic_ambient_compatibility sp hx) P =
      paperPointEvaluation hx (cyclicCoordinatePullback d sp P) := by
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective P
  exact cycle_specializes hx p

/-- The actual cyclic point map returns to the same complex state after
three changes, including on every singular stratum and at the vertex. -/
theorem cycle_complex_state_returns {d : V} (sp : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) :
    cycleComplexState (cyclic_ambient_compatibility (cyclic_spectrum sp) (cyclic_ambient_compatibility sp hx))=x := by
  let hy:=cyclic_ambient_compatibility sp hx
  let hz:=cyclic_ambient_compatibility (cyclic_spectrum sp) hy
  funext k
  change paperPointEvaluation hz (cycleQuotientState _ k)=x k
  rw [←cyclic_pullback_coordinates _ (cyclic_spectrum (cyclic_spectrum sp)) k,
    cyclic_quotient_specializes (cyclic_spectrum sp) hy,cyclic_quotient_specializes sp hx]
  change paperPointEvaluation hx (threeCyclicPullbacks d sp (paperCoordinates _ k))=x k
  rw [three_pullbacks_coordinates]
  exact eval_X .. 

end
end Ericksen.Plane
