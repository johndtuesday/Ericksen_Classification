import Ericksen.EulerMetricCurrent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- Spherical radius in the original Cartesian coordinates. -/
def normRadius (p : V) := Real.sqrt (dot p p)

/-- Cosine of colatitude about the third Cartesian axis. -/
def axialCosine (p : V) := p 2 / normRadius p

/-- Degree-two axisymmetric scalar field associated with an angular norm. -/
def homogeneousNormField (N : ℝ → ℝ) (p : V) := normRadius p^2*N (axialCosine p)

private theorem radius_square (p : V) : normRadius p^2=dot p p :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem radius_differential {p : V} (hp : 0<normRadius p) :
    HasFDerivAt normRadius ((normRadius p)⁻¹ • axisForm p) p := by
  have ds : HasFDerivAt (fun z : V => dot z z) (2 • axisForm p : V →L[ℝ] ℝ) p := by
    have d : DifferentiableAt ℝ (fun z : V => dot z z) p :=
      DifferentiableAt.sum (u:=Finset.univ) fun i _ => (differentiableAt_apply i p).mul (differentiableAt_apply i p)
    apply d.hasFDerivAt.congr_fderiv
    ext v
    have h := Tilt.dot_derivative (fun _ => v) id id (x:=p) differentiableAt_id differentiableAt_id
    change fderiv ℝ (fun z => dot z z) p v=_
    change fderiv ℝ (fun z => dot z z) p v=dot (fderiv ℝ id p v) p+dot p (fderiv ℝ id p v) at h
    rw [h,fderiv_id,ContinuousLinearMap.id_apply,show dot v p=dot p v from dotProduct_comm ..]
    simp [axisForm_apply,two_smul]
  have nz : dot p p≠0 := (Real.sqrt_pos.mp hp).ne'
  have d := (Real.hasDerivAt_sqrt nz).comp_hasFDerivAt (f:=fun z : V => dot z z) p ds
  apply d.congr_fderiv
  ext v
  simp [normRadius,axisForm_apply,smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr (Real.sqrt_pos.mp hp)).ne']
  ring

private theorem latitude_diff {p : V} (hp : 0<normRadius p) : DifferentiableAt ℝ axialCosine p := by
  have d := ((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt (x:=p)).mul ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p (radius_differential hp))
  simpa only [axialCosine,Function.comp_def,div_eq_mul_inv,ContinuousLinearMap.proj_apply] using d.differentiableAt

/-- Directional derivative of z/ρ for any direction, including the
Euler and axial directions used in the spherical divergence. -/
theorem axial_cosine_derivative {p : V} (hp : 0<normRadius p) (v : V) :
    fderiv ℝ axialCosine p v=(v 2-axialCosine p*(dot p v/normRadius p))/normRadius p := by
  let proj := (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)
  have d := (proj.hasFDerivAt (x:=p)).mul ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p (radius_differential hp))
  change fderiv ℝ (fun z => proj z/normRadius z) p v=_
  simp only [div_eq_mul_inv]
  simp only [Function.comp_def] at d
  rw [d.fderiv]
  simp [proj,axialCosine,axisForm_apply]
  field_simp [hp.ne']
  ring

/-- Cartesian gradient entries for the squared-radius angular field. -/
theorem homogeneous_norm_gradient {N : ℝ → ℝ} {p : V} (hp : 0<normRadius p)
    (dn : DifferentiableAt ℝ N (axialCosine p)) (i : Fin 3) :
    partialD i (homogeneousNormField N) p=
      (2*N (axialCosine p)-axialCosine p*deriv N (axialCosine p))*p i+
      normRadius p*deriv N (axialCosine p)*basisVector i 2 := by
  let r := normRadius p
  let u := axialCosine p
  have d := ((radius_differential hp).mul (radius_differential hp)).mul (dn.hasDerivAt.comp_hasFDerivAt p (latitude_diff hp).hasFDerivAt)
  change fderiv ℝ (fun z => normRadius z^2*(N ∘ axialCosine) z) p (basisVector i)=_
  rw [show (fun z => normRadius z^2*(N ∘ axialCosine) z)=(fun z => (normRadius z*normRadius z)*(N ∘ axialCosine) z) by simp [pow_two],d.fderiv]
  by_cases h : (2:Fin 3)=i <;> simp [axisForm_apply,axial_cosine_derivative hp,dot,basisVector,h] <;> field_simp [hp.ne'] <;> ring

private theorem weighted_radial_divergence (A B : V → ℝ) {p : V}
    (da : DifferentiableAt ℝ A p) (db : DifferentiableAt ℝ B p) :
    (∑ i : Fin 3,partialD i (fun z : V => A z*z i + B z*basisVector i 2) p) =
      3*A p+fderiv ℝ A p p+fderiv ℝ B p (basisVector 2) := by
  have each (i : Fin 3) : partialD i (fun z : V => A z*z i+B z*basisVector i 2) p =
      A p + p i*fderiv ℝ A p (basisVector i)+fderiv ℝ B p (basisVector i)*basisVector i 2 := by
    let pr := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
    have d := (da.hasFDerivAt.mul (pr.hasFDerivAt (x:=p))).add (db.hasFDerivAt.mul_const (basisVector i 2))
    change fderiv ℝ (fun z => A z*pr z+B z*basisVector i 2) p (basisVector i)=_
    rw [d.fderiv]; by_cases h : (2:Fin 3)=i <;> simp [pr,basisVector,mul_comm,h]
  have sum : (∑ i,p i*fderiv ℝ A p (basisVector i))=fderiv ℝ A p p := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fderiv ℝ A p) (basis_sum p)
  simp only [each,Finset.sum_add_distrib,sum]
  simp [basisVector,Fin.sum_univ_three]

/-- The three-dimensional Cartesian Laplacian of ρ²N(z/ρ), evaluated
away from the origin, equals the degree-two spherical angular operator. -/
theorem spherical_norm_laplacian (N : ℝ → ℝ) {p : V} (hp : 0<normRadius p)
    (reg : ContDiffAt ℝ 2 N (axialCosine p)) :
    let u := axialCosine p
    shearLaplacian (homogeneousNormField N) p =
      6*N u + deriv (fun t => (1-t^2)*deriv N t) u := by
  intro u
  let A := fun t => 2*N t-t*deriv N t
  let B := fun q => normRadius q*deriv N (axialCosine q)
  have dn := reg.differentiableAt (by norm_num)
  have dd : DifferentiableAt ℝ (deriv N) u :=
    ((reg.fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
  have da : DifferentiableAt ℝ A u := ((differentiableAt_const _).mul dn).sub (differentiableAt_id.mul dd)
  have da' := da.hasDerivAt.comp_hasFDerivAt p (latitude_diff hp).hasFDerivAt
  have db := (radius_differential hp).mul (dd.hasDerivAt.comp_hasFDerivAt p (latitude_diff hp).hasFDerivAt)
  have grad (i : Fin 3) : partialD i (homogeneousNormField N) =ᶠ[𝓝 p]
      fun q => A (axialCosine q)*q i+B q*basisVector i 2 := by
    filter_upwards [(radius_differential hp).continuousAt.eventually (lt_mem_nhds hp),
      (latitude_diff hp).continuousAt.eventually (reg.eventually (by norm_num))] with q hq hN
    exact homogeneous_norm_gradient hq (hN.differentiableAt (by norm_num)) i
  have rad : fderiv ℝ axialCosine p p=0 := by
    rw [axial_cosine_derivative hp,←radius_square]
    unfold axialCosine; field_simp [hp.ne']; ring
  have axial := axial_cosine_derivative hp (basisVector 2)
  have div : shearLaplacian (homogeneousNormField N) p =
      3*A u+fderiv ℝ (A ∘ axialCosine) p p+fderiv ℝ B p (basisVector 2) := by
    change _=3*(A ∘ axialCosine) p+fderiv ℝ (A ∘ axialCosine) p p+fderiv ℝ B p (basisVector 2)
    rw [←weighted_radial_divergence (A ∘ axialCosine) B da'.differentiableAt db.differentiableAt]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (grad i).fderiv_eq _
  have rhs := (((hasDerivAt_id' u).pow 2).const_sub 1).mul dd.hasDerivAt
  rw [div,da'.fderiv,show fderiv ℝ B p=_ from db.fderiv,rhs.deriv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,rad,mul_zero,
    Function.comp_apply,A,u,axial,axisForm_apply]
  simp [dot,basisVector,axialCosine]
  field_simp [hp.ne']; ring

end
end Ericksen.Plane
