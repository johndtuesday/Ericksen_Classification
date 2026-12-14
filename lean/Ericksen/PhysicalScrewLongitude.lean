import Ericksen.PhysicalScrewPolarFlow

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The physical flow rotates the material ruler by exactly the accumulated longitude. -/
theorem screw_pose_rotation {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (τ : ℝ) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    KillingFlow.rotationMatrix s τ*g.Q=g.Q*F3.rotation (w*τ) := by
  intro g w
  let h : Motion := ⟨F3.rotation (w*τ),F3.rotation_transpose_mul _,(screwSignedPitch s*τ) • basisVector 2⟩
  have eq : (flowMotion s τ).act ∘ g.act=g.act ∘ h.act := by
    funext v
    simpa only [Function.comp_apply,flowMotion_act] using screw_pose_flow ss axis m τ v
  have id := congrArg (fun H=>jac H 0) eq
  dsimp only at id
  rw [jac_comp _ _ _ ((flowMotion s τ).act_deriv _).differentiableAt (g.act_deriv _).differentiableAt,
    jac_comp _ _ _ (g.act_deriv _).differentiableAt (h.act_deriv _).differentiableAt] at id
  simpa only [Motion.jac_act] using id

/-- The height of the source meridian point that reaches a given physical
polar point includes the signed axial drift during the change in longitude. -/
def screwMeridianLabel (w p : ℝ) (u : V) : P := ![u 0,u 2-p*(u 1/w)]

/-- Sweeping the corrected meridian point gives the posed polar point at
every real longitude, including more than a full turn. -/
theorem screw_sweep_longitude {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (u : V) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    let y := screwMeridianLabel w (screwSignedPitch s) u
    KillingFlow.act s (u 1/w) (m.atCoord (y 0) (y 1))=g.act (F3.source u) := by
  intro g w y
  rw [←screw_pose_section ss axis m,screw_pose_flow ss axis m]
  apply congrArg g.act
  change screwPolarAction w _ _ (cyl (y 0) 0 (y 1))=F3.source u
  have nonzero := (screw_pose_spin ss axis m).1.ne'
  have angle : w*(u 1/w)=u 1 := by field_simp [show w≠0 from nonzero]
  ext i; fin_cases i <;>
    simp [screwPolarAction,F3.rotation,cyl,F3.source,mulVec,dotProduct,Fin.sum_univ_three,basisVector,y,screwMeridianLabel,angle] <;> ring

end
end Ericksen.Plane.CylinderModes
