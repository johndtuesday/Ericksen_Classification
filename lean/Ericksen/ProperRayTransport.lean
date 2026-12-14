import Ericksen.ProperPlanarFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At arbitrary centered positions two successive proper flow times add. -/
theorem proper_ray_add (Y : Generator 1) (q x : V) (h t : ℝ) :
    properRay Y q x (h+t)=properRay Y q (properRay Y q x t) h := by
  simp [properRay,Real.exp_add,rotation_add,map_smul,smul_smul]

/-- The physical orbit velocity transforms by exactly the same homothety
and rotation as a displacement vector. -/
theorem proper_ray_velocity (Y : Generator 1) (q x : V) (cen : Y.field q=0) (h : ℝ) :
    Y.field (properRay Y q x h)=Real.exp h • (rotationMatrix (sphereRotation 0 Y.spin) h).mulVec (Y.field x) := by
  have shift : HasDerivAt (fun t : ℝ=>h+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add h
  have a:=(proper_ray_time Y q x cen (h+0)).2.scomp 0 shift
  have b:=(proper_ray_position Y q h x).comp_hasDerivAt_of_eq 0 (proper_ray_time Y q x cen 0).2 (proper_ray_time Y q x cen 0).1.symm
  have eq : (fun t=>properRay Y q x (h+t))=(fun t=>properRay Y q (properRay Y q x t) h):=funext (proper_ray_add Y q x h)
  rw [matrix_action]
  simpa only [add_zero,one_mul,one_smul,mul_one,(proper_ray_time Y q x cen 0).1,ContinuousLinearMap.smul_apply] using
    a.unique (b.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eq))

/-- The full Cartesian metric current is covariant under the actual field
flow whenever the placement intertwines the two fields on a germ. -/
theorem proper_ray_stress_transport (Y D : Generator 1) (q p : V) (cy : Y.field q=0) (cd : D.field p=0)
    (F : V → V) (x : V) (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (Y.field y)=D.field (F y)) :
    ∀ᶠ h in 𝓝 (0:ℝ),let Q:=rotationMatrix (sphereRotation 0 Y.spin) h
      (pullMetric F (properRay Y q x h)).mulVec (Y.field (properRay Y q x h))=
        Real.exp h • Q.mulVec ((pullMetric F x).mulVec (Y.field x)) := by
  have fixed : Tendsto (fun t : ℝ=>(x,t)) (𝓝 0) (𝓝 (x,0)):=tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [fixed.eventually (proper_metric_covariance Y D q p cy cd F x law)] with h eq
  dsimp only at eq ⊢
  rw [eq,proper_ray_velocity Y q x cy h,mulVec_smul]
  congr 1
  simp only [BlockStress.conjugate, mulVec_mulVec,Matrix.mul_assoc,orthogonal,mul_one]

end
end Ericksen.Plane.Dilation
