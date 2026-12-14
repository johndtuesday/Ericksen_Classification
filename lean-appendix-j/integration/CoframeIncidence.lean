import CoframeFamily
import HeisenbergComponent
import CylinderCharts

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I

/-- When the two published minors are available in the given labeling,
membership of the selected rows follows from the original seeds and the
single redundant-row identity in the arithmetic input. -/
theorem paper_center_pivot (component : I ∈ (paperIdeal d).minimalPrimes)
    {s u : ℝ} (input : ∀ v w : ℂ, jointNullCenter s u ![1,v,w] →
      heisenbergState v w ∈ zeroLocus I → HeisenbergMinorInput d v w s u) :
    CenterPivot I s u := by
  apply center_pivot_of_tests (p := heisenbergCoframeRows d)
  intro v w null point
  have H := input v w null point
  refine ⟨fun off => ?_,fun on => ⟨progression_minor_rows_mem component,H.progression on⟩⟩
  obtain ⟨rel,det⟩ := H.ordinary off
  exact ⟨ordinary_minor_rows_mem component ⟨_,rel⟩,det⟩

theorem component_large_trdeg (prime : I.IsPrime) (large : 3 < ringKrullDim Q) :
    3 < Algebra.trdeg ℂ Q := by
  by_contra! small
  apply (not_le_of_gt large)
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro P h
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at h
  subst P
  exact small

/-- The geometric data may use different fields, spaces, and intersection
rings for different components and families. -/
def RealizedFamily (d : V) (Z : Ideal StateRing) : Prop :=
  ∃ (K Y R : Type) (_fieldK : Field K) (_charK : CharZero K) (_algK : Algebra ℂ K) (_ringR : CommRing R),
    Nonempty (FamilyGeometry K Y R Z (circuitColumns d))

/-- Conditional J.S2 for the original paper ideal. The input is required
only on the minimal family under consideration. -/
theorem paper_family_cylinder (component : I ∈ (paperIdeal d).minimalPrimes)
    (spec : Spectrum d) (large : 3 < ringKrullDim Q)
    (tests : CenterPivot I (d 0 / d 1) (d 2 / d 1)) {P : Ideal Q}
    (family : PuncturedMinimal (liftedField component) (bracketClass I) P)
    (geom : RealizedFamily d (P.comap (Ideal.Quotient.mk I))) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧
      cylinderState r a b ∈ zeroLocus (P.comap (Ideal.Quotient.mk I)) ∧
      cylinderState r a b ∈ zeroLocus I := by
  haveI := component.1.1
  obtain ⟨K,Y,R,fieldK,charK,algK,ringR,⟨G⟩⟩ := geom
  exact family_meets_cylinder (normalized_ruler spec) I (family_contains_component_ideal I P)
    (component_scale_closed component) (component_large_trdeg component.1.1 large) tests
    (componentFrameDerivative component) (componentEulerDerivative component)
    (component_columns component) (component_euler_column component) (component_euler_bracket component)
    (component_bracket_rows component) (fun y _ _ => circuit_spatial_coframe d spec y)
    (coframe_fixed_ranks component spec family) G

/-- The remaining hypotheses for incidence on an oversized component.
The second quantifier is over the original minimal differential primes. -/
structure ComponentGeometry (component : I ∈ (paperIdeal d).minimalPrimes) : Prop where
  pivot : CenterPivot I (d 0 / d 1) (d 2 / d 1)
  geometry : ∀ P : Ideal Q, PuncturedMinimal (liftedField component) (bracketClass I) P →
    RealizedFamily d (P.comap (Ideal.Quotient.mk I))

theorem paper_component_cylinder (spec : Spectrum d)
    (component : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < ringKrullDim Q) (data : ComponentGeometry component) :
    ∃ x ∈ cylinderRays, x ∈ zeroLocus I := by
  obtain ⟨P,fam,_⟩ := coframe_minimal_family component spec large
  obtain ⟨r,a,b,ne,_,inc⟩ :=
    paper_family_cylinder component spec large data.pivot fam (data.geometry P fam)
  exact ⟨_,⟨r,a,b,ne,rfl⟩,inc⟩

end Ericksen.AppendixJ.Integration
