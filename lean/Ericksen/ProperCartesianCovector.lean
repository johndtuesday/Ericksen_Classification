import Ericksen.ProperBandRadialPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Euclidean vector representing the orbit time form of a given velocity. -/
def properTimeVector (v : V) : V := (dot v v)⁻¹ • v

/-- Difference of the two orbit time covectors in the input ruler of a
Cartesian map with derivative matrix J and corresponding velocities u and v. -/
def properRelativeTime (J : Mat) (u v : V) : V :=
  properTimeVector u-J.transpose.mulVec (properTimeVector v)

/-- The reciprocal computed directly from the physical map derivative in
Cartesian coordinates. For the spatial ruler F is the inverse placement. -/
def properCartesianReciprocal (F : V → V) (D Y : Generator 1) (z : V) : ℝ :=
  let time (a w : V):=dot a w/dot a a
  let b : V:=fun i=>time (D.field z) (basisVector i)-
    time (Y.field (F z)) (fderiv ℝ F z (basisVector i))
  (Real.sqrt (dot (D.field z) (D.field z)*dot b b))⁻¹

/-- Reading the relative time form on a Cartesian basis vector gives the
corresponding entry of the matrix pullback difference. -/
theorem proper_relative_time_entry (F : V → V) (z u v : V) (df : DifferentiableAt ℝ F z) (i : Fin 3) :
    properRelativeTime (chartJac F z) u v i=
      dot u (basisVector i)/dot u u-dot v (fderiv ℝ F z (basisVector i))/dot v v := by
  have us : dot u (basisVector i)=u i:=by simp [dot,basisVector]
  rw [us,chartJac_eq df]
  unfold properRelativeTime properTimeVector
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_smul]
  change _-(dot v v)⁻¹*(∑ j, fderiv ℝ F z (basisVector i) j*v j)=_
  simp only [dot,div_eq_mul_inv];simp only [mul_comm]

/-- At differentiability points the directly measured reciprocal equals
the speed-weighted norm computed from the two Cartesian velocity vectors. -/
theorem proper_reciprocal_matrix (F : V → V) (D Y : Generator 1) (z : V) (df : DifferentiableAt ℝ F z) :
    let b:=properRelativeTime (chartJac F z) (D.field z) (Y.field (F z))
    properCartesianReciprocal F D Y z=(Real.sqrt (dot (D.field z) (D.field z)*dot b b))⁻¹ := by
  unfold properCartesianReciprocal;dsimp only
  rw [show (fun i=>dot (D.field z) (basisVector i)/dot (D.field z) (D.field z)-
      dot (Y.field (F z)) (fderiv ℝ F z (basisVector i))/dot (Y.field (F z)) (Y.field (F z)))=_
      from funext fun i=>(proper_relative_time_entry F z (D.field z) (Y.field (F z)) df i).symm]

/-- A common length dilation multiplies a velocity's time covector by
the inverse factor, with the same rotation. -/
theorem proper_time_transform (g : Generator 0) (h k : ℝ) (v : V) :
    properTimeVector (k • (rotationMatrix g h).mulVec v)=k⁻¹ • (rotationMatrix g h).mulVec (properTimeVector v) := by
  have rot:=dot_preserved g h v v
  rw [←matrix_action] at rot
  unfold properTimeVector
  rw [show dot (k • (rotationMatrix g h).mulVec v) (k • (rotationMatrix g h).mulVec v)=k^2*dot v v by
    change dotProduct _ _=_;rw [smul_dotProduct,dotProduct_smul];change k*(k*dot _ _)=_
    rw [rot];ring]
  rw [mulVec_smul,smul_smul,smul_smul]
  by_cases zero : k=0
  · simp [zero]
  · congr 1;by_cases dv : dot v v=0
    · simp [dv]
    · field_simp;ring

/-- If the two derivatives intertwine their rotations, the pulled-back
difference transforms by the inverse length scale and the input rotation. -/
theorem proper_relative_time_transform (g f : Generator 0) (h k : ℝ) (J A : Mat) (u v : V)
    (cov : A*rotationMatrix g h=rotationMatrix f h*J) :
    properRelativeTime A (k • (rotationMatrix g h).mulVec u) (k • (rotationMatrix f h).mulVec v)=
      k⁻¹ • (rotationMatrix g h).mulVec (properRelativeTime J u v) := by
  let Q:=rotationMatrix g h;let R:=rotationMatrix f h
  have back : A=R*J*Q.transpose:=by rw [←cov,Matrix.mul_assoc,mul_eq_one_comm.mp (orthogonal g h),mul_one]
  have con : A.transpose*R=Q*J.transpose:=by
    rw [back,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc,orthogonal f h,mul_one]
  unfold properRelativeTime
  rw [proper_time_transform,proper_time_transform,mulVec_smul,mulVec_sub,smul_sub, mulVec_mulVec,mulVec_mulVec,con]

/-- Speed squared cancels the inverse squared dilation of the relative
time form, including when its length is zero. -/
theorem proper_weight_invariant (g : Generator 0) (h k : ℝ) (nz : k≠0) (u b : V) :
    let Q:=rotationMatrix g h
    dot (k • Q.mulVec u) (k • Q.mulVec u)*dot (k⁻¹ • Q.mulVec b) (k⁻¹ • Q.mulVec b)=dot u u*dot b b := by
  have sq (a : ℝ) (v : V) : dot (a • (rotationMatrix g h).mulVec v) (a • (rotationMatrix g h).mulVec v)=a^2*dot v v:=by
    change dotProduct _ _=_;rw [smul_dotProduct,dotProduct_smul];change a*(a*dot _ _)=_
    rw [matrix_action,dot_preserved];ring
  dsimp only;rw [sq,sq];field_simp;ring

end
end Ericksen.Plane.Dilation
