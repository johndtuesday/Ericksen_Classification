import Ericksen.LocalPureRotationContinuation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- Without assuming the compatible-state dimension bound, a noncylindrical
local pure pair at nonzero pressure has a compact complete normalized
meridian through its own measured mark of complex closure dimension above two.
The entire real closure retains the two original spins and measured slopes. -/
theorem local_noncylinder_large_meridian {d : V} (m : RotationMark d)
    (slope : measuredSlope m) (nc : ¬Nonempty (MarkedCylinder m.frame.chart)) :
    let S := m.source.spin
    let T := m.target.spin
    let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
    let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
    ∃ (r : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ),0<r ∧
      speedSq m.source m.frame.chart.base.coords=r^2*dot S S ∧ z 0 r=normMark m.frame m.target r ∧
      IsCompact (meridianStateClosure z) ∧ meridianStateClosure z⊆prescribedSpinMarks d S T k l ∧
      2<ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure z))) ∧
      (∀ a : ℝ,0<a → ∀ i,HasDerivAt (z i) (a⁻¹ • stateField d (dot S S) 0 (z i a)) a) ∧
      (∀ a : ℝ,0<a → ∀ i,HasDerivAt (fun t => z t a) (a⁻¹ • stateField d (dot S S) 1 (z i a)) i) := by
  intro S T k l
  obtain ⟨r,pr,speed,hx⟩ := local_rotation_measured_radius m
  obtain ⟨z,mark,comp,inside,rad,ax⟩ := complete_prescribed_spin_meridian
    m.positive m.simple m.sourceSpin m.targetSpin hx pr
  refine ⟨r,z,pr,speed,mark,comp,inside,lt_of_not_ge ?_,rad,ax⟩
  intro dim
  have seed := prescribed_spin_actual hx
  rw [←mark] at seed
  obtain ⟨_,all⟩ := low_dimensional_meridian_rigidity m.positive m.simple slope pr z seed comp dim rad ax
  exact nc (cylinder_of_same_readings m.frame m.source m.target m.positive m.simple pr m.sourceSpin
    m.targetSpin m.sourcePure m.targetPure m.motionMatch speed slope (mark ▸ (all r pr 0).2))

/-- With the compatible-state bound, classifying all local off-axis
pure-rotation germs at this spectrum reduces exactly to classifying those
whose forward and inverse slopes both vanish. -/
theorem local_rotation_classification_at_bound {d : V} (bound : DimensionBound d) :
    (∀ m : RotationMark d,Nonempty (MarkedCylinder m.frame.chart)) ↔
    (∀ m : RotationMark d,¬measuredSlope m → Nonempty (MarkedCylinder m.frame.chart)) := by
  refine ⟨fun all m _ => all m,fun zero m => ?_⟩
  by_cases slope : measuredSlope m
  · exact local_nonzero_rotation_cylinder m slope bound
  · exact zero m slope

end
end Ericksen.Plane.CylinderModes
