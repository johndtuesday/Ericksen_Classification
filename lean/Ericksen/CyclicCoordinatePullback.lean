import Ericksen.CyclicAmbientReconstruction

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- Cyclic relabeling induces a complex algebra homomorphism on the actual
radical coordinate rings, contravariantly from the new labels to the old. -/
def cyclicCoordinatePullback (d : V) (sp : Spectrum d) :
    (StateRing ⧸ paperIdeal (d ∘ Spectrum.nextIndex)) →ₐ[ℂ] (StateRing ⧸ paperIdeal d) :=
  Ideal.Quotient.liftₐ _ (aeval (cycleQuotientState d))
    (fun _ hp=>cyclic_quotient_ideal (cyclic_reconstruction_laws d sp) hp)

/-- The quotient homomorphism sends the seventeen coordinate classes to
the actual cyclic state, including both prolonged readings. -/
theorem cyclic_pullback_coordinates (d : V) (sp : Spectrum d) (k : Fin 17) :
    cyclicCoordinatePullback d sp (paperCoordinates (d ∘ Spectrum.nextIndex) k)=cycleQuotientState d k :=
  aeval_X _ _

/-- The quotient homomorphism intertwines the two sets of determining fields
on every regular function, with the same cyclic change of direction. -/
theorem cyclic_pullback_derivative (d : V) (sp : Spectrum d) (i : Fin 3)
    (P : StateRing ⧸ paperIdeal (d ∘ Spectrum.nextIndex)) :
    cyclicCoordinatePullback d sp (paperFrameDerivative (d ∘ Spectrum.nextIndex) i P) =
      paperFrameDerivative d (Spectrum.nextIndex i) (cyclicCoordinatePullback d sp P) := by
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective P
  exact (differential_state_evaluation _ i (cycleQuotientState d) _
    (cyclic_all_coordinate_laws (cyclic_reconstruction_laws d sp) i) p).symm

/-- Pullback on the bracket classes is the signed cyclic permutation. -/
theorem cyclic_pullback_brackets (d : V) (sp : Spectrum d) (j : Fin 9) :
    cyclicCoordinatePullback d sp (quotientBracketReadings (d ∘ Spectrum.nextIndex) j) =
      cycleBracketReadings (quotientBracketReadings d) j :=
  (cyclic_pullback_coordinates ..).trans ((cycle_state_blocks ..).1 j)

/-- Three successive pullbacks, between the original and thrice-relabeled spectra. -/
def threeCyclicPullbacks (d : V) (sp : Spectrum d) :=
  (cyclicCoordinatePullback d sp).comp
    ((cyclicCoordinatePullback _ (cyclic_spectrum sp)).comp
      (cyclicCoordinatePullback _ (cyclic_spectrum (cyclic_spectrum sp))))

/-- Three cyclic pullbacks respect each original directional derivative with no index shift. -/
theorem three_pullbacks_derivative (d : V) (sp : Spectrum d) (i : Fin 3)
    (z : StateRing ⧸ paperIdeal (((d ∘ Spectrum.nextIndex) ∘ Spectrum.nextIndex) ∘ Spectrum.nextIndex)) :
    threeCyclicPullbacks d sp (paperFrameDerivative _ i z) = paperFrameDerivative d i (threeCyclicPullbacks d sp z) := by
  have undo : Spectrum.nextIndex (Spectrum.nextIndex (Spectrum.nextIndex i))=i := by fin_cases i <;> rfl
  simp only [threeCyclicPullbacks,AlgHom.comp_apply,cyclic_pullback_derivative,undo]

/-- Three cyclic changes return all nine bracket classes with their original signs. -/
theorem three_pullbacks_brackets (d : V) (sp : Spectrum d) (j : Fin 9) :
    threeCyclicPullbacks d sp (quotientBracketReadings _ j)=quotientBracketReadings d j := by
  have row (a : V) (s : Spectrum a) (v : Fin 9 → StateRing ⧸ paperIdeal (a ∘ Spectrum.nextIndex)) (k : Fin 9) :
      cyclicCoordinatePullback a s (cycleBracketReadings v k) =
        cycleBracketReadings (fun l=>cyclicCoordinatePullback a s (v l)) k :=
    map_cycle_brackets (cyclicCoordinatePullback a s).toLinearMap.toAddMonoidHom v k
  simp only [threeCyclicPullbacks,AlgHom.comp_apply,cyclic_pullback_brackets,row]
  exact congrFun (cycle_brackets_three (quotientBracketReadings d)) j

end
end Ericksen.Plane
