import Ericksen.CylinderCanonicalReading
import Ericksen.CylinderSpectralTangent
import Ericksen.CylinderStrainJetTransport
import Ericksen.CylinderQuotientRecovery
import Ericksen.RotationCylinderObligations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- Every archived off-axis physical rotation mark supplies a positive radius
and belongs to the state locus with its own two angular speeds and force slopes. -/
theorem rotation_mark_locus {d : V} (m : RotationMark d) :
    ∃ r : ℝ, 0<r ∧ normMark m.frame m.target r ∈ actualLocus d
      (dot m.source.spin m.source.spin) (dot m.target.spin m.target.spin)
      (forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords)
      (forceSlope (inverseCoord m.frame.chart) m.target m.frame.point) := by
  let Y := m.source.field m.frame.chart.base.coords
  let G := dot m.source.spin m.source.spin
  have positive (v : V) (nv : v≠0) : 0<dot v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun eq => nv (dotProduct_self_eq_zero.mp eq.symm))
  have pg : 0<G := positive m.source.spin m.sourceSpin
  have py : 0<dot Y Y := positive Y m.sourceOff
  let r := Real.sqrt (dot Y Y/G)
  have pr : 0<r := Real.sqrt_pos.mpr (div_pos py pg)
  refine ⟨r,pr,m.frame,m.source,m.target,r,pr,m.sourceSpin,m.targetSpin,rfl,rfl,
    m.sourcePure,m.targetPure,m.motionMatch,?_,rfl,rfl,rfl⟩
  change dot Y Y=(Real.sqrt (dot Y Y/G))^2*G
  rw [Real.sq_sqrt (div_pos py pg).le,div_mul_cancel₀ _ pg.ne']

/-- Finite radial response equations and visibility suffice at a common
stationary mark for square zero, extreme-space annihilation and the three-weight decomposition. -/
theorem finite_tests_tangent_modes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l α β δ shear K : ℝ) (ang : β≠0) (ax : δ≠0) (p : AugmentedIndex → ℝ)
    (rf : stateField d G 0 p=0) (zf : stateField d G 1 p=0)
    (visible : ∀ u : idealTangent (actualLocus d G H k l) p,
      (∀ i,fderiv ℝ (observation d G i) p u.val=0) → u=0)
    (responses : ∀ u : idealTangent (actualLocus d G H k l) p,∀ j,fderiv ℝ (radialResidual d G K j) p u.val=0) :
    let A := physicalOperator pos inj G H k l p 0 rf
    let B := physicalOperator pos inj G H k l p 1 zf
    ∀ u, B (B u)=0 ∧ (A u=(-2:ℝ) • u ∨ A u=u → B u=0) ∧
      ∃ x y z, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z := by
  obtain ⟨h⟩ := canonical_tangent_reading pos inj G H k l α β δ shear K ang ax p rf visible responses
  exact physical_tangent_modes pos inj G H k l p rf zf h

end
end Ericksen.Plane.CylinderModes
