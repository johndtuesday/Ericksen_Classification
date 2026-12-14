import Ericksen.PrescribedSpinClocks

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- The physical source radius of a specified off-axis mark and its own
representative in the set with both Cartesian spins prescribed. -/
theorem local_rotation_measured_radius {d : V} (m : RotationMark d) :
    let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
    let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
    ∃ r : ℝ,0<r ∧ speedSq m.source m.frame.chart.base.coords=r^2*dot m.source.spin m.source.spin ∧
      normMark m.frame m.target r∈prescribedSpinMarks d m.source.spin m.target.spin k l := by
  intro k l
  let Y := m.source.field m.frame.chart.base.coords
  let G := dot m.source.spin m.source.spin
  have positive (v : V) (nv : v≠0) : 0<dot v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun eq => nv (dotProduct_self_eq_zero.mp eq.symm))
  have pg := positive _ m.sourceSpin
  have py := positive _ m.sourceOff
  let r := Real.sqrt (dot Y Y/G)
  have pr : 0<r := Real.sqrt_pos.mpr (div_pos py pg)
  have speed : speedSq m.source m.frame.chart.base.coords=r^2*G := by
    change dot Y Y=(Real.sqrt (dot Y Y/G))^2*G
    rw [Real.sq_sqrt (div_pos py pg).le,div_mul_cancel₀ _ pg.ne']
  let w : FixedRotationMark d G (dot m.target.spin m.target.spin) k l :=
    ⟨m.frame,m.source,m.target,r,pr,m.sourceSpin,m.targetSpin,rfl,rfl,m.sourcePure,m.targetPure,m.motionMatch,speed,rfl,rfl⟩
  exact ⟨r,pr,speed,w,rfl,rfl,rfl⟩

/-- Every local off-axis matched pure-rotation germ at a positive simple
spectrum has a bounded complete normalized meridian through its specified
physical mark. No pressure sign or algebraic dimension bound is required. -/
theorem local_pure_rotation_continuation {d : V} (m : RotationMark d) : HasBoundedMeridian m := by
  obtain ⟨r,pr,speed,hx⟩ := local_rotation_measured_radius m
  obtain ⟨z,base,compact,_,rad,ax⟩ := complete_prescribed_spin_meridian m.positive m.simple m.sourceSpin m.targetSpin hx pr
  exact ⟨r,0,z,pr,speed,base,compact.isBounded,rad,ax⟩

/-- Nonzero measured pressure on a local pure-rotation germ implies
regular logarithmic-cylinder agreement on its own Cartesian chart under
the compatible-state transcendence-degree bound. -/
theorem local_nonzero_rotation_cylinder {d : V} (m : RotationMark d)
    (slope : measuredSlope m) (bound : DimensionBound d) : Nonempty (MarkedCylinder m.frame.chart) :=
  rotation_cylinder_from_bounded_meridian m slope bound (local_pure_rotation_continuation m)

/-- Both actual pressure slopes of the local pure pair have opposite signs
and their negative ratio selects a unique principal squared stretch. -/
theorem local_rotation_signed_resonance {d : V} (m : RotationMark d)
    (slope : measuredSlope m) (bound : DimensionBound d) :
    let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
    let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
    k≠0 ∧ k*l<0 ∧ ∃! j,-l/k=d j := by
  intro k l
  obtain ⟨r,pr,speed,_⟩ := local_rotation_measured_radius m
  apply witnessed_rotation_resonance m.positive m.simple slope (G:=dot m.source.spin m.source.spin)
    (H:=dot m.target.spin m.target.spin) (x:=normMark m.frame m.target r)
  exact ⟨m.frame,m.source,m.target,r,pr,m.sourceSpin,m.targetSpin,rfl,rfl,m.sourcePure,m.targetPure,
    m.motionMatch,speed,rfl,rfl,rfl,local_nonzero_rotation_cylinder m slope bound⟩

/-- On the nonzero-pressure branch the three principal twists vanish
throughout a real neighborhood of the original spatial point. -/
theorem local_rotation_twists_vanish {d : V} (m : RotationMark d)
    (slope : measuredSlope m) (bound : DimensionBound d) :
    ∀ᶠ y in 𝓝 m.frame.point,∀ i,principalTwist m.frame.axes i y=0 := by
  obtain ⟨w⟩ := local_nonzero_rotation_cylinder m slope bound
  exact listed_logCylinder_twists_germ m.frame m.simple w.listed

/-- Under the compatible-state bound, any nonzero principal twist of a
local off-axis pure pair forces both of its measured pressure slopes to vanish. -/
theorem local_rotation_pressure_of_twist {d : V} (m : RotationMark d) (bound : DimensionBound d)
    (twist : ∃ i,principalTwist m.frame.axes i m.frame.point≠0) :
    forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords=0 ∧
      forceSlope (inverseCoord m.frame.chart) m.target m.frame.point=0 := by
  obtain ⟨i,h⟩ := twist
  have no : ¬measuredSlope m := fun nz => h ((local_rotation_twists_vanish m nz bound).self_of_nhds i)
  simpa only [measuredSlope,not_or,not_not] using no

end
end Ericksen.Plane.CylinderModes
