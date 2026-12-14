import Ericksen.CyclicStateCommutators
import Ericksen.CyclicPivotEquations

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- The remaining finite reconstruction tests for cyclic relabeling, in the
original radical coordinate ring and before taking any zero-force slice. -/
structure CyclicReconstructionLaws (d : V) : Prop where
  coordinates : ∀ i k, ¬cyclicPivotEntry i k → cyclicCoordinateLaw d i k
  lower : ∀ j, aeval (cycleQuotientState d) (MvPolynomial.map Complex.ofRealHom
    (lowerDebt (d ∘ Spectrum.nextIndex) (geometricRhs (d ∘ Spectrum.nextIndex)) (retainedLower j)))=0
  third : ∀ j, aeval (cycleQuotientState d) (MvPolynomial.map Complex.ofRealHom
    (thirdDebt (d ∘ Spectrum.nextIndex) (geometricRhs (d ∘ Spectrum.nextIndex)) (thirdComplement j)))=0

/-- The 43 remaining coordinate tests supply the full 51 equations; the eight pivots are automatic. -/
theorem cyclic_all_coordinate_laws {d : V} (h : CyclicReconstructionLaws d) (i : Fin 3) (k : Fin 17) :
    cyclicCoordinateLaw d i k := by
  by_cases pivot : cyclicPivotEntry i k
  · exact cyclic_pivot_law d pivot
  · exact h.coordinates i k pivot

/-- Finite reconstruction compatibility implies the fully prolonged ideal
inclusion. Commutator residuals and their arbitrary derivatives are accounted
for without pointwise tangency or any smoothness assumption on the cone. -/
theorem cyclic_quotient_ideal {d : V} (h : CyclicReconstructionLaws d) :
    paperIdeal (d ∘ Spectrum.nextIndex) ≤ RingHom.ker
      (aeval (cycleQuotientState d) : StateRing →ₐ[ℂ] _).toRingHom := by
  letI : IsReduced (StateRing ⧸ paperIdeal d) :=
    (paperIdeal d).isRadical_iff_quotient_reduced.mp (Ideal.radical_isRadical _)
  apply differential_state_paper_ideal _ _ (fun i=>paperFrameDerivative d (Spectrum.nextIndex i))
    (cyclic_all_coordinate_laws h)
  rintro p ((⟨j,rfl⟩|⟨j,rfl⟩)|⟨i,j,k,rfl⟩)
  · exact h.lower j
  · exact h.third j
  · exact differential_state_defect _ _ _ (cyclic_all_coordinate_laws h) (cycle_quotient_commutator d) i j k

/-- Specialization of a cyclic quotient coordinate commutes with evaluation
of every complex polynomial at the relabeled point. -/
theorem cycle_specializes {d : V} {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) (P : StateRing) :
    eval (cycleComplexState hx) P = paperPointEvaluation hx (aeval (cycleQuotientState d) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C,aeval_C]
    change c=eval x (C c)
    simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j h => simp only [map_mul,eval_X,aeval_X,h];rfl

/-- Under the finite reconstruction identities, every compatible complex
point is compatible after one cyclic change of labels. -/
theorem cycle_preserves_complex_compatibility {d : V} (h : CyclicReconstructionLaws d)
    {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) :
    cycleComplexState hx ∈ zeroLocus (paperIdeal (d ∘ Spectrum.nextIndex)) := by
  intro p hp
  have vanish : aeval (cycleQuotientState d) p=0 := cyclic_quotient_ideal h hp
  rw [cycle_specializes,vanish,map_zero]

end
end Ericksen.Plane
