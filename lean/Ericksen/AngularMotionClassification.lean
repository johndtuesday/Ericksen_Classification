import Ericksen.PhysicalRotationQuotient
import Ericksen.LocalAngularBlowdown

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix ScrewExterior

/-- A pure angular generator in either ruler forces local cylinder agreement
on the supplied chart, along with vanishing of every principal twist nearby. -/
theorem bounded_one_pure_angular_cylinder {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t)
    (pure : dot s.spin s.translation=0 ∨ dot t.spin t.translation=0) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  obtain ⟨c⟩ := cylinder_of_one_pure_angular_generator (fun m=>local_bounded_pure_rotation_cylinder m bound)
    f pos inj s t ns push pure
  exact ⟨⟨c⟩,listed_logCylinder_twists_germ f inj c.listed⟩

/-- Under the fixed-spectrum dimension bound a nonzero twist allows only
two translations or two genuinely pitched screws in the spectral pitch interval. -/
theorem bounded_twisting_killing_types {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0)
    (push : forwardMatch f s t) (twist : ∃ j,principalTwist f.axes j f.point≠0) :
    (s.spin=0 ∧ t.spin=0) ∨
    (s.spin≠0 ∧ t.spin≠0 ∧ 0<pitchSquare s ∧ 0<pitchSquare t ∧
      pitchSquare t / pitchSquare s∈Icc (Finset.univ.inf' Finset.univ_nonempty d)
        (Finset.univ.sup' Finset.univ_nonempty d)) :=
  twisting_killing_types_of_rotation_classification (fun m=>local_bounded_pure_rotation_cylinder m bound)
    f pos inj s t push twist

/-- A matched angular pair of arbitrary pitch has a physical cylinder tangent
carrying its original pressure readings, even when the initial mark is on an axis. -/
theorem bounded_angular_cylinder_tangent {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0)
    (ns : s.spin≠0) (push : forwardMatch f s t) :
    ∃ b : AngularBlowdown d s t (forceSlope (placed f.chart) s f.chart.base.coords)
      (forceSlope (inverseCoord f.chart) t f.point),Nonempty (MarkedCylinder b.mark.frame.chart) :=
  local_angular_cylinder_tangent (fun m=>local_bounded_pure_rotation_cylinder m bound) f pos inj s t ns push

end
end Ericksen.Plane.CylinderModes
