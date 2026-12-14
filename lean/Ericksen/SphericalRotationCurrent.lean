import Ericksen.AngularCurrentSquare

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

private theorem sph_weight {t : ℝ} (h : t∈Ioo (-1:ℝ) 1) : 0<1-t^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+t by linarith only [h.1])]

/-- In radius, longitude and signed latitude the spherical Piola
cofactor is a diagonal scaling of the transposed Cartesian Jacobian. -/
theorem spherical_cofactor_rows {q : V} (hr : 0<q 0) (ht : q 2∈Ioo (-1:ℝ) 1) :
    let w := 1-(q 2)^2
    let A := jac angularSphere q
    A.adjugate=diagonal (![(q 0)^2,w⁻¹,w]:V)*A.transpose := by
  intro w A
  let s := Real.sqrt w
  have ps : 0<s := Real.sqrt_pos.mpr (sph_weight ht)
  have sqr : s^2=w := Real.sq_sqrt (sph_weight ht).le
  have dv : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2)) (-q 2/s) (q 2) := by
    convert (Real.hasDerivAt_sqrt (sph_weight ht).ne').comp (q 2) (((hasDerivAt_id' (q 2)).pow 2).const_sub 1) using 1
    dsimp [s,w]; field_simp [ps.ne']; ring
  let r := q 0
  let z := q 2
  let B : Mat := !![s,0,r*(-z/s);0,r*s,0;z,0,r]
  have row : A=F3.rotation (q 1)*B := by
    have d := dv.comp_hasFDerivAt q ((pr 2).hasFDerivAt (x:=q))
    have f := F3.cylJac _ _ _ q (((pr 0).hasFDerivAt (x:=q)).mul d) ((pr 1).hasFDerivAt (x:=q))
      (((pr 0).hasFDerivAt (x:=q)).mul ((pr 2).hasFDerivAt (x:=q)))
    refine f.trans (congrArg (F3.rotation (q 1)* ·) ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,r,z,s,w,pr,basisVector]
  have unit : IsUnit A := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((angular_sphere_determinant ht).symm ▸ pow_ne_zero 2 hr.ne'))
  apply unit.mul_right_cancel
  rw [adjugate_mul,show A.det=(q 0)^2 from angular_sphere_determinant ht,Matrix.mul_assoc,row,transpose_mul,
    ←Matrix.mul_assoc (B.transpose*(F3.rotation (q 1)).transpose),Matrix.mul_assoc B.transpose,F3.rotation_transpose_mul,mul_one]
  have circle : s^2+z^2=1 := by rw [sqr]; dsimp [w,z]; ring
  rw [←sqr]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B,diagonal_mul,mul_apply,Fin.sum_univ_three,Matrix.one_apply,r] <;>
    field_simp [ps.ne'] <;> ring_nf <;> first | exact circle | simp | linear_combination -(q 0)^2*s^2*circle

/-- The transported rotation flux in spherical coordinates is the
three weighted inner products of the target rotation with the actual
columns of the spherical placement. -/
theorem spherical_rotation_flux_at {f : V → V} {q : V} {k : ℝ} (hr : 0<q 0) (ht : q 2∈Ioo (-1:ℝ) 1)
    (df : DifferentiableAt ℝ f (angularSphere q))
    (rot : fderiv ℝ f (angularSphere q) ((axisRotation 1).field (angularSphere q))=
      (axisRotation k).field (f (angularSphere q))) :
    let P := f ∘ angularSphere
    let D : V := ![(q 0)^2,(1-(q 2)^2)⁻¹,1-(q 2)^2]
    ∀ i : Fin 3,piolaFlux angularSphere (killingFlux (pullMetric f) (axisRotation 1)) q i=
      D i*dot (fderiv ℝ P q (basisVector i)) ((axisRotation k).field (P q)) := by
  intro P D i
  let A := jac angularSphere q
  let F := jac f (angularSphere q)
  have ds := (angular_sphere_smooth ht).differentiableAt (by norm_num)
  have row : jac P q=F*A := jac_comp f angularSphere q df ds
  unfold piolaFlux killingFlux pullMetric
  rw [chartJac_eq ds,chartJac_eq df,←mulVec_mulVec,mat_action,rot,spherical_cofactor_rows hr ht]
  change ((diagonal D*A.transpose).mulVec (F.transpose.mulVec ((axisRotation k).field (P q)))) i=_
  rw [mulVec_mulVec,Matrix.mul_assoc,←transpose_mul,←row,←mulVec_mulVec,mulVec_diagonal]
  rfl

/-- A marked Euler match and rotation match identify the radial and
longitude columns of the actual placement in source spherical parameters. -/
theorem spherical_physical_columns {f : V → V} {q : V} {k η : ℝ} (ht : q 2∈Ioo (-1:ℝ) 1)
    (df : DifferentiableAt ℝ f (angularSphere q))
    (rot : fderiv ℝ f (angularSphere q) ((axisRotation 1).field (angularSphere q))=(axisRotation k).field (f (angularSphere q)))
    (dil : fderiv ℝ f (angularSphere q) (angularSphere q)=f (angularSphere q)+η • (axisRotation k).field (f (angularSphere q))) :
    let P := f ∘ angularSphere
    let K := (axisRotation k).field (P q)
    q 0 • fderiv ℝ P q (basisVector 0)=P q+η • K ∧ fderiv ℝ P q (basisVector 1)=K := by
  intro P K
  have eq := fderiv_comp q df ((angular_sphere_smooth ht).differentiableAt (by norm_num))
  change fderiv ℝ P q=_ at eq
  rw [←map_smul,eq]
  have ang := spherical_longitude_column ht 1
  rw [one_smul] at ang
  rw [ContinuousLinearMap.comp_apply,spherical_euler_column ht,ContinuousLinearMap.comp_apply,ang]
  exact ⟨dil,rot⟩

end
end Ericksen.Plane
