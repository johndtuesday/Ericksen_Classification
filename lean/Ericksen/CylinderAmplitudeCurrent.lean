import Ericksen.CylinderAxisMatch

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- Horizontal linear part of the material Killing current. Its real
diagonal and skew part are recorded in the fixed source coordinates. -/
def cylinderCurrentMatrix (h β ω : ℝ) : Mat := !![ω*h,-ω*β,0;ω*β,ω*h,0;0,0,0]

/-- At arbitrary radius and angle the physical current of a centered
field is affine in Cartesian coordinates, allowing axial drift. -/
theorem cylinder_current_block (a M K b ω u r θ z : ℝ) :
    let L := logShearBlock a M K b
    (F3.rotation θ).mulVec ((L.transpose*L).mulVec (![0,ω*r,u] : V)) =
      (cylinderCurrentMatrix (a^2*M*K) (a^2*M^2) ω).mulVec (cyl r θ z) + ![0,0,b^2*u] := by
  intro L
  funext i
  fin_cases i <;> simp [L,logShearBlock,F3.rotation,cylinderCurrentMatrix,cyl,mul_apply,mulVec,dotProduct,Fin.sum_univ_three] <;> ring_nf
  simp

/-- The divergence of a fixed affine current in any rigid pose is the
trace of its linear part in the unposed coordinates. -/
theorem posed_affine_current_divergence (g : Motion) (H : Mat) (v x : V) :
    vectorDiv (fun y => g.Q.mulVec (H.mulVec (g.undo y)+v)) x = H.trace := by
  let F := fun y => g.Q.mulVec (H.mulVec (g.undo y)+v)
  have u := ((linear H).hasFDerivAt.comp x (g.undo_deriv x)).add_const v
  have der := (linear g.Q).hasFDerivAt.comp x u
  have dF : HasFDerivAt F ((linear g.Q).comp ((linear H).comp (linear g.Q.transpose))) x := by
    simpa only [F,Function.comp_def,linear_apply] using der
  have j : jac F x = g.Q*H*g.Q.transpose := by
    ext i k
    change fderiv ℝ F x (basisVector k) i=_
    rw [dF.fderiv]
    simp only [ContinuousLinearMap.comp_apply,linear_apply,mulVec_mulVec,←Matrix.mul_assoc]
    simp [mulVec,dotProduct,basisVector]
  change Matrix.trace (chartJac F x)=_
  rw [chartJac_eq dF.differentiableAt,j,trace_mul_cycle,g.orthogonal,one_mul]

/-- Germ of the actual Cartesian material current at the marked point.
The fixed skew component and possible axial drift are retained. -/
theorem marked_cylinder_current_germ {c : Chart} (m : MarkedCylinder c) (s : Generator 0)
    (center : cylinderCentered (cylinderPoseSpin m.g s) (cylinderPoseShift m.g s)) :
    let ω := (cylinderPoseSpin m.g s) 2
    let H := cylinderCurrentMatrix (m.A^2*m.M*m.K) (m.A^2*m.M^2) ω
    killingFlux (pullMetric (placed c)) s =ᶠ[𝓝 c.base.coords] fun x =>
      m.g.Q.mulVec (H.mulVec (m.g.undo x)+![0,0,m.E^2*(cylinderPoseShift m.g s) 2]) := by
  intro ω H
  let src := m.g.act ∘ F3.source
  have mp : Filter.map src (𝓝 m.o)=𝓝 c.base.coords := by
    change Filter.map (m.g.act ∘ F3.source) _ = _
    rw [←Filter.map_map,F3.source_map_nhds _ m.regular,m.g.map_act]
    exact congrArg nhds m.mark
  have mem : ∀ᶠ q in 𝓝 m.o,src q ∈ c.source := by
    change c.source ∈ Filter.map src (𝓝 m.o); rw [mp]; exact c.openSource.mem_nhds c.hasBase
  rw [←mp]
  change ∀ᶠ q in 𝓝 m.o, killingFlux (pullMetric (placed c)) s (src q)=_
  filter_upwards [marked_cylinder_gradient m,mem] with q grad hx
  let S := posedPolarFrame m.g (q 1)
  let T := posedPolarFrame m.h (m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R)
  let L := logShearBlock m.A m.M m.K m.E
  have df : DifferentiableAt ℝ (placed c) (src q) := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have gram : pullMetric (placed c) (src q)=S*(L.transpose*L)*S.transpose := by
    rw [pullMetric,chartJac_eq df,show jac (placed c) (src q)=T*L*S.transpose from grad]
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc T.transpose T,
      show T.transpose*T=1 from posed_polar_frame_orthogonal _ _,one_mul]
  have reading : S.transpose.mulVec (s.field (src q)) = ![0,ω*q 0,(cylinderPoseShift m.g s) 2] := by
    simpa only [S,src,posedPolarFrame,transpose_mul,←mulVec_mulVec,Function.comp_apply,F3.source,cylinder_pose_field,
      cylinderFieldReading,ω] using cylinder_reading_centered _ _ center (q 0) (q 1) (q 2)
  rw [killingFlux,gram,←mulVec_mulVec,reading,←mulVec_mulVec]
  change (m.g.Q*F3.rotation _).mulVec _=_
  rw [←mulVec_mulVec,cylinder_current_block (z := q 2)]
  simp only [H,src,F3.source,Function.comp_apply,Motion.undo_act]

/-- Forward pressure slope of the specified centered material generator
on the actual posed cylinder. No inverse generator is needed here. -/
theorem marked_cylinder_forward_amplitude {c : Chart} (m : MarkedCylinder c) (s : Generator 0)
    (center : cylinderCentered (cylinderPoseSpin m.g s) (cylinderPoseShift m.g s)) :
    forceSlope (placed c) s c.base.coords=2*(cylinderPoseSpin m.g s) 2*(m.A^2*m.M*m.K) := by
  let x := c.base.coords
  have sm : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  rw [forceSlope,←killing_flux_div _ _ (pullMetric_diff _ sm) (Eventually.of_forall (pullMetric_symmetric _)),
    vector_div_of_germ (marked_cylinder_current_germ m s center),posed_affine_current_divergence]
  simp [cylinderCurrentMatrix,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  ring

end
end Ericksen.Plane
