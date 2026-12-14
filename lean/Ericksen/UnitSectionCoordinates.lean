import Ericksen.DevelopedPoleSpiralTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The log-cylinder label of a point of the unit sphere, retaining its real longitude. -/
def poleUnitLabel (z : shellStrip) : V :=
  ![Real.log (Real.sin z.val.1),z.val.2,Real.cos z.val.1]

/-- The unit shell has similarity time zero. Its colatitude is recovered in the open strip. -/
theorem pole_unit_polar (z : shellStrip) :
    tubeLogPolar (poleUnitLabel z)=![1,0,z.val.1] := by
  have ps:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  simp [tubeLogPolar,poleUnitLabel,Real.exp_log ps,Real.sin_sq_add_cos_sq,
    Real.arccos_cos z.property.1.1.le z.property.1.2.le]

/-- The lifted shell label is recovered exactly for every spin rate. -/
theorem pole_unit_shell (ω : ℝ) (z : shellStrip) : tubeShellLabel ω (poleUnitLabel z)=z := by
  apply Subtype.ext
  change (tubeLogPolar (poleUnitLabel z) 2,z.val.2-ω*tubeLogPolar (poleUnitLabel z) 1)=z.val
  rw [pole_unit_polar];simp

/-- Shell restriction of a developed family is precomposition with the source rotor.
The two similarity flows cancel separately at zero time. -/
theorem pole_unit_development {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (z : shellStrip) : ∃ f : BasedFrame d,S z∈graph (placed f.chart) univ ∧
      placed (g.frame (poleUnitLabel z)).chart=placed f.chart ∘ U.mulVec := by
  obtain ⟨f,_,gr,eq⟩:=g.shell (poleUnitLabel z)
  rw [pole_unit_shell] at gr
  refine ⟨f,gr,?_⟩
  rw [eq,pole_unit_polar];funext x
  simp [polarTransport,properRay,rotation_zero]

/-- In the original Cartesian ruler this point is the section's sphere projection. -/
theorem pole_unit_position (U : Mat) (ort : U.transpose*U=1) (z : shellStrip) :
    U.mulVec (tubeLogPosition (poleUnitLabel z))=(angularSphereMap U ort z.val).val := by
  simp [tubeLogPosition,poleUnitLabel,angularSphereMap,regularShellMark,shellPoint,polarDirections,cyl,
    Real.exp_log (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2)]
  rfl

end
end Ericksen.Plane.Dilation
