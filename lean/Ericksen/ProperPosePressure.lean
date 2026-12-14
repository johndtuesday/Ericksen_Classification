import Ericksen.LocalPureRotationDimension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian

/-- The chart Jacobian after independent proper rigid changes of both Cartesian coordinate systems. -/
theorem paired_pose_jacobian (p q : SourcePose) (F : V → V) (z : V)
    (df : DifferentiableAt ℝ F (p.act z)) :
    jac (posedPlacement p q F) z=q.Q.transpose*jac F (p.act z)*p.Q := by
  ext i j
  have e := posed_placement_derivative p q F z (basisVector j) df
  rw [←mat_action F, mulVec_mulVec,mulVec_mulVec] at e
  simpa only [jac,show ∀ M : Mat,M.mulVec (basisVector j)=fun i => M i j from
    fun M => by ext k; simp [mulVec,dotProduct,basisVector]] using congrFun e i

/-- In the fixed material pose the pulled-back metric is exactly the orthogonal
conjugate of the old material metric on a neighborhood of a regular point. -/
theorem paired_pose_metric {F : V → V} (p q : SourcePose) {o : V}
    (reg : ContDiffAt ℝ 2 F (p.act o)) :
    pullMetric (posedPlacement p q F) =ᶠ[𝓝 o] rulerStress (pullMetric F) p.shift 1 p.Q.transpose := by
  have a (x : V) : HasFDerivAt p.act (Cartesian.linear p.Q) x := (Cartesian.linear p.Q).hasFDerivAt.add_const _
  have b (x : V) : DifferentiableAt ℝ q.back x :=
    (Cartesian.linear q.Q.transpose).differentiableAt.comp x (differentiableAt_id.sub_const q.shift)
  filter_upwards [(a o).continuousAt.eventually (reg.eventually (by norm_num))] with x hx
  have df := hx.differentiableAt (by norm_num : 1≤(2:WithTop ℕ∞))
  have dg : DifferentiableAt ℝ (posedPlacement p q F) x := (b _).comp x (df.comp x (a x).differentiableAt)
  have act : rulerPoint p.shift 1 p.Q.transpose x=p.act x := by
    simp [rulerPoint,SourcePose.act,Cartesian.linear_apply,add_comm]
  simp only [rulerStress,BlockStress.conjugate,act,pullMetric,chartJac_eq df,chartJac_eq dg,paired_pose_jacobian p q F x df,
    transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc q.Q q.Q.transpose,mul_eq_one_comm.mp q.unit,one_mul]

/-- The actual force slope is invariant under independent proper source and
target poses when the posed Killing field has the corresponding value at the mark. -/
theorem paired_pose_force_slope (p q : SourcePose) (F : V → V) (s t : Generator 0) (o : V)
    (reg : ContDiffAt ℝ 2 F (p.act o)) (field : p.Q.mulVec (t.field o)=s.field (p.act o)) :
    forceSlope (posedPlacement p q F) t o=forceSlope F s (p.act o) := by
  have act : rulerPoint p.shift 1 p.Q.transpose o=p.act o := by
    simp [rulerPoint,SourcePose.act,Cartesian.linear_apply,add_comm]
  have ort : p.Q.transpose.transpose*p.Q.transpose=1 := by
    rw [transpose_transpose]; exact mul_eq_one_comm.mp p.unit
  have div : divergence (pullMetric (posedPlacement p q F)) o=
      p.Q.transpose.mulVec (divergence (pullMetric F) (p.act o)) := by
    rw [divergence_of_germ (paired_pose_metric p q reg)]
    ext i
    rw [ruler_stress_div _ _ _ _ ort _ (by rw [act];exact pullMetric_diff _ reg) i,act,one_mul]
    exact dotProduct_comm _ _
  unfold forceSlope
  rw [div,←field]
  change dotProduct (p.Q.transpose.mulVec _) _=dotProduct _ (p.Q.mulVec _)
  rw [←vecMul_transpose,dotProduct_mulVec,transpose_transpose]

end
end Ericksen.Plane.CylinderModes
