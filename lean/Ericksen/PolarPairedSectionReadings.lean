import Ericksen.PolarSourceSectionLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The physical target section obtained by placing the source section,
subtracting an arbitrary target origin and measuring in units of the zoom. -/
def poleImageSection (s : OrbitSection) (F : V→V) (o : V) : OrbitSection :=
  {s with origin:=o,position:=fun x=>s.scale⁻¹ • (F (physicalPoint s x)-o)}

/-- An arbitrary target recentering disappears after restoring the physical
point, and the common zoom scale cancels in each of the two tangent columns. -/
theorem pole_image_section_data (s : OrbitSection) (F : V→V) (o : V) (x : P) (nz : s.scale≠0)
    (ds : DifferentiableAt ℝ s.position x) (df : DifferentiableAt ℝ F (physicalPoint s x)) :
    let t:=poleImageSection s F o
    physicalPoint t x=F (physicalPoint s x) ∧
    ∀ i,t.tangent i x=fderiv ℝ F (physicalPoint s x) (s.tangent i x) := by
  intro t
  constructor
  · change o+s.scale • (s.scale⁻¹ • (F (physicalPoint s x)-o))=_
    rw [smul_smul,mul_inv_cancel₀ nz,one_smul];abel
  · intro i
    have p:=(ds.hasFDerivAt.const_smul s.scale).const_add s.origin
    have j:=((df.hasFDerivAt.comp x p).sub_const o).const_smul s.scale⁻¹
    change fderiv ℝ (fun z=>s.scale⁻¹ • (F (physicalPoint s z)-o)) x _=_
    rw [show fderiv ℝ (fun z=>s.scale⁻¹ • (F (physicalPoint s z)-o)) x=_ from j.fderiv]
    simp [OrbitSection.tangent,dir,ContinuousLinearMap.comp_apply,smul_smul,nz]

/-- At determinant one the inverse of the tracked strain tensor is the full
pullback metric of the actual placement. -/
theorem pole_strain_pullback (F : V→V) (x : V) (df : DifferentiableAt ℝ F x) (vol : (jac F x).det=1) :
    (inverseStrain F x)⁻¹=pullMetric F x := by
  let J:=jac F x
  have cancel : J*J.adjugate=1:=by rw [mul_adjugate,show J.det=1 from vol,one_smul]
  rw [pullMetric,chartJac_eq df]
  apply Matrix.inv_eq_left_inv
  change (J.transpose*J)*(J.adjugate*J.adjugate.transpose)=1
  rw [←Matrix.mul_assoc,Matrix.mul_assoc J.transpose,cancel,mul_one]
  have back : J.adjugate*J=1:=by rw [adjugate_mul,show J.det=1 from vol,one_smul]
  simpa only [transpose_mul,transpose_one] using congrArg Matrix.transpose back

/-- A pair of pushed displacements is measured by the symmetric pullback
metric in the source, without choosing target axes. -/
theorem pole_metric_pair (F : V→V) (x a b : V) (df : DifferentiableAt ℝ F x) :
    dot (fderiv ℝ F x a) (fderiv ℝ F x b)=dot a ((pullMetric F x).mulVec b) := by
  simp only [pullMetric,chartJac_eq df,←mat_action]
  change dotProduct _ _=dotProduct _ _
  conv_rhs => rw [←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]

/-- For matched fields in a volume-preserving chart the signed target
density equals the source density exactly. The target speed, mixed entries
and unprojected tangent Gram are computed from the inverse tracked strain. -/
theorem pole_paired_section_readings (s : OrbitSection) (F : V→V) (o : V) (Y D : Generator 1)
    (x : P) (nz : s.scale≠0) (ds : DifferentiableAt ℝ s.position x)
    (df : DifferentiableAt ℝ F (physicalPoint s x)) (vol : (jac F (physicalPoint s x)).det=1)
    (matchF : fderiv ℝ F (physicalPoint s x) (Y.field (physicalPoint s x))=D.field (F (physicalPoint s x))) :
    let S:=properOrbitReading Y s x
    let T:=properOrbitReading D (poleImageSection s F o) x
    let M:=(inverseStrain F (physicalPoint s x))⁻¹
    T.density x=S.density x ∧ T.speed x=dot (S.velocity x) (M.mulVec (S.velocity x)) ∧
    (∀ i,T.mixed i x=dot (S.velocity x) (M.mulVec (S.tangent i x))) ∧
    ∀ i j,dot (T.tangent i x) (T.tangent j x)=dot (S.tangent i x) (M.mulVec (S.tangent j x)) := by
  intro S T M
  let y:=physicalPoint s x
  let J:=fderiv ℝ F y
  obtain ⟨point,tg⟩:=pole_image_section_data s F o x nz ds df
  have v : T.velocity x=J (S.velocity x):=by
    rw [proper_reading_velocity,proper_reading_velocity]
    change D.field (physicalPoint (poleImageSection s F o) x)=J (Y.field y)
    rw [point];exact matchF.symm
  have tang (i) : T.tangent i x=J (S.tangent i x):=tg i
  have pair (a b : V) : dot (J a) (J b)=dot a (M.mulVec b):=by
    rw [show M=pullMetric F y from pole_strain_pullback F y df vol]
    exact pole_metric_pair F y a b df
  refine ⟨?_,?_,?_,?_⟩
  · simp only [OrbitSection.density,v,tang]
    simpa only [mat_action,show (jac F y).det=1 from vol,one_mul] using triple_volume (jac F y) (S.velocity x) (S.tangent 0 x) (S.tangent 1 x)
  · change dot (T.velocity x) (T.velocity x)=_;rw [v,pair]
  · intro i;change dot (T.velocity x) (T.tangent i x)=_;rw [v,tang,pair]
  · intro i j;rw [tang,tang,pair]

end
end Ericksen.Plane.Dilation
