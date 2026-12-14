import Ericksen.JointSimilarityFlow

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Differentiating finite matching at fixed time cancels the common positive
scale. The remaining factors are the rotations in the two Cartesian rulers. -/
theorem proper_jacobian_transport (D Y : Generator 1) (p q : V) (t : ℝ) (F : V → V) (x : V)
    (eq : (fun z=>F (properRay D p z t)) =ᶠ[𝓝 x] fun z=>properRay Y q (F z) t)
    (df : DifferentiableAt ℝ F x) (de : DifferentiableAt ℝ F (properRay D p x t)) :
    chartJac F (properRay D p x t)*rotationMatrix (sphereRotation 0 D.spin) t=
      rotationMatrix (sphereRotation 0 Y.spin) t*chartJac F x := by
  let a:=sphereRotation 0 D.spin;let b:=sphereRotation 0 Y.spin
  have left:=de.hasFDerivAt.comp x (proper_ray_position D p t x)
  have right:=(proper_ray_position Y q t (F x)).comp x df.hasFDerivAt
  have cl:=left.unique (right.congr_of_eventuallyEq eq)
  have applied (v : V) := DFunLike.congr_fun cl v
  have rot (v : V) : fderiv ℝ F (properRay D p x t) (linearPart a t v)=linearPart b t (fderiv ℝ F x v):=by
    apply smul_right_injective V (Real.exp_ne_zero t)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul] using applied v
  have mat (v : V) : (chartJac F (properRay D p x t)*rotationMatrix a t).mulVec v=(rotationMatrix b t*chartJac F x).mulVec v:=by
    simpa only [←mulVec_mulVec,matrix_action,chartJac_eq de,chartJac_eq df,mat_action] using
      (show (chartJac F (properRay D p x t)).mulVec ((rotationMatrix a t).mulVec v)=
          (rotationMatrix b t).mulVec ((chartJac F x).mulVec v) by
        rw [matrix_action,matrix_action,chartJac_eq de,chartJac_eq df,mat_action,mat_action];exact rot v)
  ext i j;simpa [mulVec,dotProduct,basisVector,a,b] using congrFun (mat (basisVector j)) i

/-- The pullback Gram transforms by orthogonal conjugation throughout a
joint position-time neighborhood for any matched proper generators. -/
theorem proper_metric_covariance (D Y : Generator 1) (p q : V) (dp : D.field p=0) (yq : Y.field q=0)
    (F : V → V) (x : V) (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D.field y)=Y.field (F y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),let Q:=rotationMatrix (sphereRotation 0 D.spin) z.2
      pullMetric F (properRay D p z.1 z.2)=BlockStress.conjugate Q (pullMetric F z.1) := by
  have near : Tendsto (fun z : V × ℝ=>properRay D p z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [(proper_ray_time D p x dp 0).1] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  filter_upwards [eventually_eventually_nhds.mpr (proper_flow_match D Y p q dp yq F x law),
    continuousAt_fst.tendsto.eventually law,near.eventually law] with z germ dz dy
  let Q:=rotationMatrix (sphereRotation 0 D.spin) z.2;let R:=rotationMatrix (sphereRotation 0 Y.spin) z.2
  let A:=chartJac F (properRay D p z.1 z.2);let B:=chartJac F z.1
  have fixed : Tendsto (fun v : V=>(v,z.2)) (𝓝 z.1) (𝓝 z):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have mat : A*Q=R*B:=proper_jacobian_transport D Y p q z.2 F z.1 (fixed.eventually germ) dz.1 dy.1
  have back : A=R*B*Q.transpose:=by rw [←mat,Matrix.mul_assoc,mul_eq_one_comm.mp (orthogonal _ _),mul_one]
  change A.transpose*A=Q*(B.transpose*B)*Q.transpose
  rw [back,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc R.transpose R,orthogonal,R,one_mul]
end
end Ericksen.Plane.Dilation
