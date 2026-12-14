import Ericksen.CylinderModeConverse
import Ericksen.BasedExteriorCompactness

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Compatibility ScrewExterior

/-- Physical data at the off-axis mark of the all-spectrum pure-rotation problem. -/
structure RotationMark (d : V) where
  frame : BasedFrame d
  source : Generator 0
  target : Generator 0
  positive : ∀ i, 0<d i
  simple : Function.Injective d
  sourceSpin : source.spin≠0
  targetSpin : target.spin≠0
  sourcePure : dot source.spin source.translation=0
  targetPure : dot target.spin target.translation=0
  sourceOff : source.field frame.chart.base.coords≠0
  targetOff : target.field frame.point≠0
  motionMatch : forwardMatch frame source target

/-- At least one of the two actual force readings is nonzero. -/
def measuredSlope {d : V} (m : RotationMark d) : Prop :=
  forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords≠0 ∨
  forceSlope (inverseCoord m.frame.chart) m.target m.frame.point≠0

/-- Two independent zero-rate vectors in the actual motion-column kernel at the mark. -/
def hasSecondDirection {d : V} (m : RotationMark d) : Prop :=
  ∃ v w : V, v≠0 ∧ (∀ a : ℝ,w≠a • v) ∧ motionColumns d m.frame.state (Fin.snoc v 0)=0 ∧
    motionColumns d m.frame.state (Fin.snoc w 0)=0

/-- An actual second measured direction closes the branch where either slope is nonzero. -/
theorem cylinder_from_measured_pair {d : V} (m : RotationMark d) (nz : measuredSlope m)
    (pair : hasSecondDirection m) : Nonempty (MarkedCylinder m.frame.chart) :=
  (cylinder_of_second_kernel m.frame m.positive m.simple m.source m.target m.sourceSpin m.targetSpin
    m.sourcePure m.targetPure m.sourceOff m.motionMatch nz pair).1

/-- Exact residual alternatives for the previous all-spectrum target. In the
nonzero-slope case only germs lacking the second measured direction remain. -/
theorem rotation_classification_reduction :
    (∀ {d : V} (m : RotationMark d), Nonempty (MarkedCylinder m.frame.chart)) ↔
    (∀ {d : V} (m : RotationMark d), ¬measuredSlope m → Nonempty (MarkedCylinder m.frame.chart)) ∧
    (∀ {d : V} (m : RotationMark d), measuredSlope m → ¬hasSecondDirection m →
      Nonempty (MarkedCylinder m.frame.chart)) := by
  constructor
  · intro all; exact ⟨fun m _ => all m,fun m _ _ => all m⟩
  · rintro ⟨flat,mixed⟩ d m
    by_cases slope : measuredSlope m
    · by_cases second : hasSecondDirection m
      · exact cylinder_from_measured_pair m slope second
      · exact mixed m slope second
    · exact flat m slope

end
end Ericksen.Plane.CylinderModes
