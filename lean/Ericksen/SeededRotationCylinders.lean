import Ericksen.ActualMeridianDimension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- One physical seed and a compact complete meridian suffice under the
compatible-state dimension bound. Every positive-radius state equals one
fixed twenty-entry reading and admits a regular cylinder witness. -/
theorem compact_seeded_rotation_cylinders {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l j r₀ : ℝ} (slope : k≠0 ∨ l≠0) (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z)) (bound : DimensionBound d)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∃ o,∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  have ne : (meridianStateClosure z).Nonempty := ⟨z j r₀,subset_closure (show _ ∈ {x | ∃ i r : ℝ,0<r ∧ z i r=x} from ⟨j,r₀,pr,rfl⟩)⟩
  rcases actual_set_dimension_alternative pos inj slope _ ne (closed_meridian_actual pos inj pr seed rad ax) bound with ⟨o,mem,w⟩ | dim
  · exact ⟨o,compact_meridian_cylinder_rigidity pos inj slope pr z seed compact mem w rad ax⟩
  · exact low_dimensional_meridian_rigidity pos inj slope pr z seed compact dim rad ax

/-- A bounded complete solution of both normalized equations through the
specified radius and the signed mark of the original pure-rotation germ. -/
def HasBoundedMeridian {d : V} (m : RotationMark d) : Prop :=
  ∃ (r₀ : ℝ) (j : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ),0<r₀ ∧
    speedSq m.source m.frame.chart.base.coords=r₀^2*dot m.source.spin m.source.spin ∧
    z j r₀=normMark m.frame m.target r₀ ∧ Bornology.IsBounded (meridianStateClosure z) ∧
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d (dot m.source.spin m.source.spin) 0 (z i r)) r) ∧
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d (dot m.source.spin m.source.spin) 1 (z i r)) i)

/-- For a local off-axis matched pure-rotation germ at nonzero measured
pressure, bounded whole-meridian continuation and the algebraic state bound
give logarithmic-cylinder agreement on the original Cartesian chart. -/
theorem rotation_cylinder_from_bounded_meridian {d : V} (m : RotationMark d) (slope : measuredSlope m)
    (bound : DimensionBound d) (continuation : HasBoundedMeridian m) :
    Nonempty (MarkedCylinder m.frame.chart) := by
  obtain ⟨r,j,z,pr,speed,eq,bdd,rad,ax⟩ := continuation
  let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
  let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
  have seed : z j r∈actualLocus d (dot m.source.spin m.source.spin) (dot m.target.spin m.target.spin) k l :=
    ⟨m.frame,m.source,m.target,r,pr,m.sourceSpin,m.targetSpin,rfl,rfl,m.sourcePure,m.targetPure,
      m.motionMatch,speed,rfl,rfl,eq⟩
  obtain ⟨_,all⟩ := compact_seeded_rotation_cylinders m.positive m.simple slope pr z seed
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,bdd⟩) bound rad ax
  exact cylinder_of_same_readings m.frame m.source m.target m.positive m.simple pr m.sourceSpin m.targetSpin
    m.sourcePure m.targetPure m.motionMatch speed slope (eq ▸ (all r pr j).2)

end
end Ericksen.Plane.CylinderModes
