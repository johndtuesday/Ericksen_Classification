import Ericksen.PhysicalRuledChart
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Universal incompressible equilibrium at one positive spatial double
spectrum supplies an open ruled chart on each measured rank-one locus.
The physical lapse and positive Gram area are affine in the same arclength. -/
theorem physical_paired_ruled_charts (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧
      spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) :
    (nonplanarProjector (spatialB c) m s (placed c c.base.coords) →
      physicalRuledChart (spatialB c) m s (placed c c.base.coords)) ∧
    (nonplanarProjector (pullMetric (placed c)) m s c.base.coords →
      physicalRuledChart (pullMetric (placed c)) m s c.base.coords) := by
  obtain ⟨current,material⟩:=physical_paired_double_rulings c inc pm ps ds spec
  exact ⟨fun h=>physical_ruled_chart_of_germ (current h),fun h=>physical_ruled_chart_of_germ (material h)⟩

end
end Ericksen.Repeated
