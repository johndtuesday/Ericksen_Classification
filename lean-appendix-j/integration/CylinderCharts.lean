import ClosedPointContact
import AppendixJ.CylinderParameters

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

/-- Nonvertex representatives of the three projective cylinder lines. -/
def cylinderRays : Set (Fin 17 → ℂ) :=
  {x | ∃ (m : Fin 3) (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b}

/-- Membership of a point in a minimal component is independent of its
nonzero scale, including when the component or the point is singular. -/
theorem scaled_point_on_component {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (t : ℂˣ) (x : Fin 17 → ℂ) :
    scale cylinderWeight t x ∈ zeroLocus I ↔ x ∈ zeroLocus I := by
  constructor
  · intro hit
    have back := component_scale_closed component t⁻¹ (scale Frame.weight t x) hit
    simpa [scale_mul] using back
  · exact component_scale_closed component t x

/-- All nonzero representatives are covered by the finite chart and one
point at infinity for each axial label. A bound at a representative
bounds every component meeting its orbit. -/
theorem cylinder_bound_from_charts (d : V)
    (finite : ∀ m u, ∀ h : cylinderState m u 1 ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) _ h ≤ 3)
    (infinity : ∀ m, ∀ h : cylinderState m 1 0 ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) _ h ≤ 3) :
    ∀ x ∈ cylinderRays, ∀ h : x ∈ zeroLocus (paperIdeal d), pointDimension (paperIdeal d) x h ≤ 3 := by
  rintro x ⟨m,a,b,nz,rfl⟩ h
  apply (point_bound_iff_components _ _ h 3).2
  intro I component hit
  rcases cylinder_chart_cover m a b nz with ⟨t,u,rep⟩ | ⟨t,rep⟩
  · rw [rep] at hit
    have atBase := (scaled_point_on_component component t _).1 hit
    have onCone := zeroLocus_anti_mono component.1.2 atBase
    exact (point_bound_iff_components _ _ onCone 3).1 (finite _ _ onCone) I component atBase
  · rw [rep] at hit
    have atBase := (scaled_point_on_component component t _).1 hit
    have onCone := zeroLocus_anti_mono component.1.2 atBase
    exact (point_bound_iff_components _ _ onCone 3).1 (infinity _ onCone) I component atBase

/-- The two geometric inputs in the normalized coordinates of the paper:
incidence on a nonvertex cylinder and local bounds on the three complete
mixing lines, including their endpoints. -/
def CylinderChartTests : Prop :=
  ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
    (∀ I ∈ (paperIdeal d).minimalPrimes, 3 < ringKrullDim (StateRing ⧸ I) →
      ∃ x ∈ cylinderRays, x ∈ zeroLocus I) ∧
    (∀ m u, ∀ h : cylinderState m u 1 ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) _ h ≤ 3) ∧
    (∀ m, ∀ h : cylinderState m 1 0 ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) _ h ≤ 3)

theorem ordered_tests_of_cylinder_charts (tests : CylinderChartTests) :
    OrderedCylinderTests (fun _ => cylinderRays) := by
  intro d pos lo hi vol
  obtain ⟨inc,finite,infinity⟩ := tests d pos lo hi vol
  exact ⟨inc,cylinder_bound_from_charts d finite infinity⟩

end Ericksen.AppendixJ.Integration
