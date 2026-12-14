import Ericksen.PhysicalScrewPolarPose

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Standard motion through time τ at angular speed w and signed axial speed p. -/
def screwPolarAction (w p τ : ℝ) (v : V) : V :=
  (F3.rotation (w*τ)).mulVec v + (p*τ) • basisVector 2

private theorem action_coords (w p τ : ℝ) (v : V) :
    screwPolarAction w p τ v = ![Real.cos (w*τ)*v 0-Real.sin (w*τ)*v 1,
      Real.sin (w*τ)*v 0+Real.cos (w*τ)*v 1,v 2+p*τ] := by
  ext i; fin_cases i <;> simp [screwPolarAction,F3.rotation,mulVec,dotProduct,Fin.sum_univ_three,basisVector] <;> ring

private theorem axial_cross (v : V) : crossProduct (basisVector 2) v = ![-v 1,v 0,0] := by
  ext i; fin_cases i <;> norm_num [basisVector,crossProduct,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]

/-- The polar formula integrates the constant-speed screw generator for all real times. -/
theorem screw_polar_action_time (w p τ : ℝ) (v : V) :
    HasDerivAt (fun a=>screwPolarAction w p a v)
      (w • crossProduct (basisVector 2) (screwPolarAction w p τ v)+p • basisVector 2) τ := by
  have da := (hasDerivAt_id' τ).const_mul w
  have dc := (Real.hasDerivAt_cos _).comp τ da
  have ds := (Real.hasDerivAt_sin _).comp τ da
  rw [axial_cross]
  simp_rw [action_coords]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((dc.mul_const (v 0)).sub (ds.mul_const (v 1))) using 1 <;> simp [basisVector,Function.comp_def] <;> ring
  · convert ((ds.mul_const (v 0)).add (dc.mul_const (v 1))) using 1 <;> simp [basisVector,Function.comp_def] <;> ring
  · convert ((hasDerivAt_id' τ).const_mul p).const_add (v 2) using 1 <;> simp [basisVector]

/-- The actual material Killing flow in its physical polar pose is exactly
the finite screw motion, with the same signed axial speed at all times. -/
theorem screw_pose_flow {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (τ : ℝ) (v : V) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    KillingFlow.act s τ (g.act v)=g.act (screwPolarAction w (screwSignedPitch s) τ v) := by
  intro g w
  apply flow_unique s isOpen_univ isPreconnected_univ (a:=fun t=>KillingFlow.act s t (g.act v))
    (b:=fun t=>g.act (screwPolarAction w (screwSignedPitch s) t v)) (fun t _=>KillingFlow.act_time s t _) _ (r₀:=0) (mem_univ _) _ (mem_univ τ)
  · intro t _
    rw [screw_pose_field ss axis m]
    exact (g.act_deriv _).comp_hasDerivAt t (screw_polar_action_time _ _ _ _)
  · simp [KillingFlow.act_zero,action_coords]
    congr 1

end
end Ericksen.Plane.CylinderModes
