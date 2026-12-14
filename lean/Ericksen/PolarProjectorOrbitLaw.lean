import Ericksen.PolarPhysicalProjectorWords

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Orthogonal pose of the fixed spectral polynomial is the pose of its
projector, for an arbitrary input matrix. -/
theorem pole_projector_conjugate (d : V) (i : Fin 3) (Q M : Mat) (ort : Q.transpose*Q=1) :
    principalProjector d (BlockStress.conjugate Q M) i=BlockStress.conjugate Q (principalProjector d M i) := by
  rw [principalProjector,BlockStress.adjugate_conj _ _ ort]
  simp [principalProjector,BlockStress.conjugate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_eq_one_comm.mp ort]

/-- Along the actual common similarity the derivative of an entry of a
material projector is the symmetric product of the director and its spin. -/
theorem pole_projector_orbit_derivative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (o q : V) (cy : Y.field o=0) (cd : D.field q=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (i a b : Fin 3) :
    let u:=materialColumns f f.point i
    let T:=fun x=>materialProjectorStress d (placed f.chart) i x a b
    fderiv ℝ T f.chart.base.coords (Y.field f.chart.base.coords)=Y.rotation u a*u b+u a*Y.rotation u b := by
  intro u T
  let p:=f.chart.base.coords
  let O:=sphereRotation 0 Y.spin
  have full:=law.and (f.chart.openSource.mem_nhds f.chart.hasBase)
  have cov:=proper_metric_covariance Y D o q cy cd (placed f.chart) p (full.mono fun x h=>
    ⟨(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds h.2)).differentiableAt (by simp),h.1⟩)
  have near : Tendsto (fun t : ℝ=>(p,t)) (𝓝 0) (𝓝 (p,0)):=tendsto_const_nhds.prodMk_nhds tendsto_id
  have curve :=proper_ray_time Y o p cy 0
  have actual:=(material_projector_smooth d f.chart i a b f.chart.hasBase).differentiableAt (by simp : 1≤(∞ : WithTop ℕ∞))
  have left:=actual.hasFDerivAt.comp_hasDerivAt_of_eq 0 curve.2 curve.1.symm
  have rt:=rotate_time O 0 u
  have eqspin : O.rotation u=Y.rotation u:=by
    rw [O.rotation_eq_cross,Y.rotation_eq_cross];change crossProduct (KillingData.generator _).spin u=_;rw [killingData_spin]
  rw [rotation_zero,eqspin] at rt
  have dc (j : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) j).hasFDerivAt.comp_hasDerivAt 0 rt
  have prod:=(dc a).mul (dc b)
  have germ : T ∘ properRay Y o p =ᶠ[𝓝 (0:ℝ)] fun t=>linearPart O t u a*linearPart O t u b:=by
    filter_upwards [near.eventually cov] with t h
    let Q:=rotationMatrix O t
    change pullMetric _ _=BlockStress.conjugate Q (pullMetric _ p) at h
    change principalProjector d (pullMetric _ _) i a b=_
    rw [h,pole_projector_conjugate d i Q _ (orthogonal ..)]
    have dyad:=material_projector_at_mark f pos inj i
    change principalProjector d (pullMetric _ p) i=vecMulVec u u at dyad
    rw [dyad,←matrix_action O t u]
    change (Q*vecMulVec u u*Q.transpose) a b=Q.mulVec u a*Q.mulVec u b
    simp [mulVec,dotProduct,mul_apply,vecMulVec,Fin.sum_univ_three];ring
  change HasDerivAt (T ∘ properRay Y o p) (fderiv ℝ T p (Y.field (properRay Y o p 0))) 0 at left
  rw [curve.1] at left
  exact (left.congr_of_eventuallyEq germ.symm).unique (by simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply,ContinuousLinearMap.proj_apply,rotation_zero,mul_comm] using prod)

/-- The absolute orbital derivative is bounded uniformly for all three
actual principal projectors by twice the source rotation norm. -/
theorem pole_projector_orbit_bound {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (o q : V) (cy : Y.field o=0) (cd : D.field q=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (i a b : Fin 3) :
    |fderiv ℝ (fun x=>materialProjectorStress d (placed f.chart) i x a b) f.chart.base.coords (Y.field f.chart.base.coords)|≤2*‖Y.rotation‖ := by
  let u:=materialColumns f f.point i
  have entry:=pole_ruler_entry_le_one (marked_director_grams f pos inj).1 i
  have pu : ‖u‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k=>by simpa [u,Real.norm_eq_abs] using entry k
  have spin (k : Fin 3) : |Y.rotation u k|≤‖Y.rotation‖:=
    (show |Y.rotation u k|≤‖Y.rotation u‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Y.rotation u) k).trans
      ((Y.rotation.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) pu))
  rw [pole_projector_orbit_derivative pos inj f Y D o q cy cd law i a b]
  apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (entry b)).trans (spin a))
    ((mul_le_of_le_one_left (abs_nonneg _) (entry a)).trans (spin b))

end
end Ericksen.Plane.Dilation
