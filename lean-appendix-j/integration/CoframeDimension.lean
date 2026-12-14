import CoframeIncidence

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I

/-- The chart bounds include the point at infinity on every line. The
geometric construction and tangent test are needed only on components
that would violate the desired bound. -/
structure PaperInputs (d : V) : Prop where
  geometry : ∀ I : Ideal StateRing, ∀ c : I ∈ (paperIdeal d).minimalPrimes,
    3 < ringKrullDim (StateRing ⧸ I) → ComponentGeometry c
  finite : ∀ m u, ∀ h : cylinderState m u 1 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3
  infinity : ∀ m, ∀ h : cylinderState m 1 0 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3

/-- The conclusion is the actual algebraic hypothesis of the original
frame argument. No separate incidence assumption is needed. -/
theorem paper_dimension_of_geometry (spec : Spectrum d) (data : PaperInputs d) :
    Frame.DimensionBound d := by
  have inc : ∀ I ∈ (paperIdeal d).minimalPrimes, 3 < ringKrullDim (StateRing ⧸ I) →
      ∃ x ∈ cylinderRays, x ∈ zeroLocus I :=
    fun I c h => paper_component_cylinder spec c h (data.geometry I c h)
  exact affine_ring_trdeg_bound _ 3 ((dimension_iff_test_on_incidence cylinderRays inc).2
    (cylinder_bound_from_charts d data.finite data.infinity))

/-- The original classification orders its three entries in decreasing
order. No permutation of the selected derivatives is used. -/
theorem decreasing_spectrum (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) :
    Spectrum d :=
  ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr hi.ne',
    sub_ne_zero.mpr (lo.trans hi).ne',sub_ne_zero.mpr lo.ne'⟩

theorem cylinder_charts_of_geometry
    (data : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → PaperInputs d) :
    CylinderChartTests := by
  intro d pos lo hi vol
  have spec := decreasing_spectrum pos lo hi
  have H := data d pos lo hi vol
  exact ⟨fun I c h => paper_component_cylinder spec c h (H.geometry I c h),H.finite,H.infinity⟩

theorem ordered_dimension_of_geometry
    (data : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → PaperInputs d) :
    ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → Frame.DimensionBound d :=
  fun d pos lo hi vol =>
    paper_dimension_of_geometry (decreasing_spectrum pos lo hi) (data d pos lo hi vol)

end Ericksen.AppendixJ.Integration
