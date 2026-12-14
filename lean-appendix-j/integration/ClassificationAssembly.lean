import CylinderCharts
import Ericksen.FiniteClassificationAssembly

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

/-- This equivalence identifies the exact remaining target of Theorem J.S1 in the
original classification. It also handles a reducible compatibility ring. -/
theorem ordered_bound_iff_component_krull :
    Variable.orderedSpectralDimensionBound ↔
    ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
      ∀ I ∈ (paperIdeal d).minimalPrimes, ringKrullDim (StateRing ⧸ I) ≤ 3 := by
  constructor
  · intro bound d pos lo hi vol I hI
    have whole := bound d pos lo hi vol
    apply dimension_of_component_trdeg (K := ℂ) I 3
    intro P hP
    have incl := hI.1.2.trans hP.1.2
    let f : (StateRing ⧸ paperIdeal d) →ₐ[ℂ] StateRing ⧸ P :=
      ⟨Ideal.Quotient.factor incl, fun _ => rfl⟩
    exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective incl)).trans whole
  · intro geometry d pos lo hi vol
    apply affine_ring_trdeg_bound _ 3
    apply dimension_of_component_trdeg (K := ℂ) _ 3
    intro I hI
    exact affine_ring_trdeg_bound _ 3 (geometry d pos lo hi vol I hI)

/-- Discharge the ordered algebraic input of the original classification
from incidence and the ambient cylinder tests. -/
theorem ordered_bound_of_incidence_tests (C : V → Set (Fin 17 → ℂ))
    (tests : OrderedCylinderTests C) : Variable.orderedSpectralDimensionBound := by
  intro d pos lo hi vol
  obtain ⟨inc,localTests⟩ := tests d pos lo hi vol
  exact affine_ring_trdeg_bound _ 3 ((dimension_iff_test_on_incidence (C d) inc).2 localTests)

/-- Apply the original classification theorem for a C³ germ directly to
the incidence and closed-point formulation of Appendix J. -/
theorem classification_of_incidence_tests (C : V → Set (Fin 17 → ℂ))
    (tests : OrderedCylinderTests C) (morrey : Variable.analyticConstraintInterior)
    {e : PartialHomeomorph V V} {x : V} (hx : x ∈ e.source) (sf : ContDiffAt ℝ 3 (e : V → V) x) :
    Variable.finiteUniversal e x ↔ Variable.finiteListedGerm e x :=
  Variable.finite_incompressible_classification morrey (ordered_bound_of_incidence_tests C tests) hx sf

/-- Apply the finite classification to explicit axial and mixing charts. -/
theorem classification_of_cylinder_charts (tests : CylinderChartTests)
    (morrey : Variable.analyticConstraintInterior) {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (sf : ContDiffAt ℝ 3 (e : V → V) x) :
    Variable.finiteUniversal e x ↔ Variable.finiteListedGerm e x :=
  classification_of_incidence_tests _ (ordered_tests_of_cylinder_charts tests) morrey hx sf

end Ericksen.AppendixJ.Integration
