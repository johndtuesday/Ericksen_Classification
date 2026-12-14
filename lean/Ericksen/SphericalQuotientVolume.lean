import Ericksen.SphericalNormLaplacian

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- Spherical material coordinates in radius, longitude and the cosine
of colatitude. The north and south poles are excluded from this chart. -/
def angularSphere (q : V) := cyl (q 0*Real.sqrt (1-(q 2)^2)) (q 1) (q 0*q 2)

/-- Spherical parameters of a homogeneous angular quotient. Longitude
is retained as a function to allow both radial and angular drift. -/
def angularTransfer (N y : ℝ → ℝ) (longitude : V → ℝ) (q : V) : V :=
  ![q 0*Real.sqrt (N (q 2)),longitude q,y (q 2)]

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

private theorem weight_pos {u : ℝ} (h : u∈Ioo (-1:ℝ) 1) : 0<1-u^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+u by linarith only [h.1])]

private theorem sine_derivative {u : ℝ} (h : u∈Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1-x^2)) (-u/Real.sqrt (1-u^2)) u := by
  have hp := weight_pos h
  convert (Real.hasDerivAt_sqrt hp.ne').comp u (((hasDerivAt_id' u).pow 2).const_sub 1) using 1
  dsimp; field_simp [(Real.sqrt_pos.mpr hp).ne']; ring

/-- A regular spherical parameter has the prescribed physical radius
and axial cosine regardless of its longitude. -/
theorem angular_sphere_readings {q : V} (hr : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) :
    normRadius (angularSphere q)=q 0 ∧ axialCosine (angularSphere q)=q 2 := by
  have sq : dot (angularSphere q) (angularSphere q)=(q 0)^2 := by
    simp only [dot,angularSphere,cyl,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    change (q 0*Real.sqrt (1-(q 2)^2)*Real.cos (q 1))*(q 0*Real.sqrt (1-(q 2)^2)*Real.cos (q 1)) + (q 0*Real.sqrt (1-(q 2)^2)*Real.sin (q 1))*(q 0*Real.sqrt (1-(q 2)^2)*Real.sin (q 1)) + (q 0*q 2)*(q 0*q 2) = (q 0)^2
    have trig := Real.sin_sq_add_cos_sq (q 1)
    have root := Real.sq_sqrt (weight_pos hu).le
    linear_combination (q 0)^2*Real.sqrt (1-(q 2)^2)^2*trig + (q 0)^2*root
  have rad : normRadius (angularSphere q)=q 0 := by rw [normRadius,sq,Real.sqrt_sq hr.le]
  refine ⟨rad,?_⟩
  rw [axialCosine,rad]
  change q 0*q 2/q 0=q 2
  field_simp [hr.ne']

theorem angular_sphere_smooth {q : V} (hu : q 2∈Ioo (-1:ℝ) 1) : ContDiffAt ℝ 2 angularSphere q := by
  have c (i : Fin 3) : ContDiffAt ℝ 2 (fun z : V => z i) q := (pr i).contDiff.contDiffAt
  have r := (c 0).mul ((contDiffAt_const.sub ((c 2).pow 2)).sqrt (weight_pos hu).ne')
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact r.mul (c 1).cos
  · exact r.mul (c 1).sin
  · exact (c 0).mul (c 2)

/-- In radius, longitude and axial cosine the oriented Cartesian
volume density is exactly ρ². -/
theorem angular_sphere_determinant {q : V} (hu : q 2∈Ioo (-1:ℝ) 1) :
    (jac angularSphere q).det=(q 0)^2 := by
  let z := q 2
  let h := Real.sqrt (1-z^2)
  have d := (sine_derivative hu).comp_hasFDerivAt q ((pr 2).hasFDerivAt (x:=q))
  have row := F3.cylJac _ _ _ q (((pr 0).hasFDerivAt (x:=q)).mul d) ((pr 1).hasFDerivAt (x:=q))
    (((pr 0).hasFDerivAt (x:=q)).mul ((pr 2).hasFDerivAt (x:=q)))
  change jac angularSphere q=_ at row
  rw [row,det_mul,F3.rotation_det,one_mul]
  simp [det_fin_three,pr,basisVector]
  have pos : 0<h := Real.sqrt_pos.mpr (weight_pos hu)
  have sq : h^2=1-z^2 := Real.sq_sqrt (weight_pos hu).le
  change h*(q 0*h)*q 0-q 0*(-z/h)*(q 0*h)*z=(q 0)^2
  field_simp [pos.ne']
  linear_combination (norm := ring_nf) (q 0)^2*h*sq

theorem angular_sphere_map_nhds {q : V} (hr : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) :
    Filter.map angularSphere (𝓝 q)=𝓝 (angularSphere q) := by
  obtain ⟨e,eq,mem,_⟩ := regular_parameters (angular_sphere_smooth hu)
    (show (jac angularSphere q).det≠0 by rw [angular_sphere_determinant hu]; exact pow_ne_zero _ hr.ne')
  simpa only [eq] using e.map_nhds_eq mem

private theorem transfer_derivative {N y : ℝ → ℝ} {φ : V → ℝ} {q : V}
    (pos : 0<N (q 2)) (dn : DifferentiableAt ℝ N (q 2)) (dy : DifferentiableAt ℝ y (q 2))
    (dφ : DifferentiableAt ℝ φ q) :
    HasFDerivAt (angularTransfer N y φ) (ContinuousLinearMap.pi
      (![q 0 • ((deriv N (q 2)/(2*Real.sqrt (N (q 2)))) • pr 2)+Real.sqrt (N (q 2)) • pr 0,
        fderiv ℝ φ q,deriv y (q 2) • pr 2] : Fin 3 → V →L[ℝ] ℝ)) q := by
  have d := (Real.hasDerivAt_sqrt pos.ne').comp (q 2) dn.hasDerivAt
  have root : HasDerivAt (fun u => Real.sqrt (N u)) (deriv N (q 2)/(2*Real.sqrt (N (q 2)))) (q 2) := by
    convert d using 1; ring
  apply hasFDerivAt_pi.mpr; intro i; fin_cases i
  · have h := root.comp_hasFDerivAt q ((pr 2).hasFDerivAt (x:=q))
    change HasFDerivAt (fun x : V => Real.sqrt (N (x 2))) _ q at h
    exact ((pr 0).hasFDerivAt (x:=q)).mul h
  · exact dφ.hasFDerivAt
  · exact dy.hasDerivAt.comp_hasFDerivAt q (pr 2).hasFDerivAt

/-- The nonlongitudinal derivatives of the actual longitude cancel
from the homogeneous parameter determinant. -/
theorem angular_transfer_determinant {N y : ℝ → ℝ} {φ : V → ℝ} {q : V} (κ : ℝ)
    (pos : 0<N (q 2)) (dn : DifferentiableAt ℝ N (q 2)) (dy : DifferentiableAt ℝ y (q 2))
    (dφ : DifferentiableAt ℝ φ q) (winding : fderiv ℝ φ q (basisVector 1)=κ) :
    (jac (angularTransfer N y φ) q).det=Real.sqrt (N (q 2))*κ*deriv y (q 2) := by
  simp [jac,(transfer_derivative pos dn dy dφ).fderiv,det_fin_three,pr,basisVector] at *
  simp [winding]

/-- Increasing longitude at unit rate is the actual centered rotation
field in Cartesian coordinates, including arbitrary material longitude. -/
theorem spherical_longitude_column {q : V} (hu : q 2∈Ioo (-1:ℝ) 1) (v : ℝ) :
    fderiv ℝ angularSphere q (v • basisVector 1)=(Meridian.axisRotation v).field (angularSphere q) := by
  have d := (sine_derivative hu).comp_hasFDerivAt q ((pr 2).hasFDerivAt (x:=q))
  have row := F3.cylJac _ _ _ q (((pr 0).hasFDerivAt (x:=q)).mul d) ((pr 1).hasFDerivAt (x:=q))
    (((pr 0).hasFDerivAt (x:=q)).mul ((pr 2).hasFDerivAt (x:=q)))
  change jac angularSphere q=_ at row
  rw [←mat_action,row,←mulVec_mulVec,Meridian.axis_rotation_field]
  ext i; fin_cases i <;> simp [pr,basisVector,mulVec,dotProduct,Fin.sum_univ_three,F3.rotation,angularSphere,cyl] <;> ring

/-- The actual differential match of the two centered rotations gives
the longitudinal rate. The source has unit angular speed. -/
theorem spherical_winding_of_rotation {f : V → V} {N y : ℝ → ℝ} {φ : V → ℝ} {κ : ℝ} {q : V}
    (hr : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) (ht : y (q 2)∈Ioo (-1:ℝ) 1)
    (pos : 0<N (q 2)) (dn : DifferentiableAt ℝ N (q 2)) (dy : DifferentiableAt ℝ y (q 2))
    (dφ : DifferentiableAt ℝ φ q) (df : DifferentiableAt ℝ f (angularSphere q))
    (rotation : fderiv ℝ f (angularSphere q) ((Meridian.axisRotation 1).field (angularSphere q))=
      (Meridian.axisRotation κ).field (f (angularSphere q)))
    (agree : f ∘ angularSphere =ᶠ[𝓝 q] angularSphere ∘ angularTransfer N y φ) :
    fderiv ℝ φ q (basisVector 1)=κ := by
  let a := angularTransfer N y φ q
  have hi : a 2∈Ioo (-1:ℝ) 1 := ht
  have hρ : 0<a 0 := mul_pos hr (Real.sqrt_pos.mpr pos)
  have det : (jac angularSphere a).det≠0 := by rw [angular_sphere_determinant hi]; exact pow_ne_zero 2 hρ.ne'
  have col : fderiv ℝ (angularTransfer N y φ) q (basisVector 1)=fderiv ℝ φ q (basisVector 1) • basisVector 1 := by
    rw [(transfer_derivative pos dn dy dφ).fderiv]
    ext i; fin_cases i <;> simp [pr,basisVector]
  have row := DFunLike.congr_fun (agree.fderiv_eq (𝕜:=ℝ)) (basisVector 1)
  rw [fderiv_comp q df ((angular_sphere_smooth hu).differentiableAt (by norm_num)),
    fderiv_comp q ((angular_sphere_smooth hi).differentiableAt (by norm_num)) (transfer_derivative pos dn dy dφ).differentiableAt] at row
  simp only [ContinuousLinearMap.comp_apply,col] at row
  have unit := spherical_longitude_column hu 1
  rw [one_smul] at unit
  rw [unit,rotation,show f (angularSphere q)=angularSphere a from agree.self_of_nhds,
    ←spherical_longitude_column hi κ] at row
  have J : Function.Injective (fderiv ℝ angularSphere a) := by
    have act : (jac angularSphere a).mulVec = fderiv ℝ angularSphere a := funext (mat_action _ _)
    rw [←act]
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  have hj := congrFun (J row) 1
  simpa [basisVector] using hj.symm

/-- Unit determinant of the physical Cartesian placement, agreement with
the spherical chart on an open germ and its measured longitudinal rate
give the spherical volume law at that angular label. -/
theorem spherical_volume_from_placement (f : V → V) (N y : ℝ → ℝ) (φ : V → ℝ) (κ : ℝ) {q : V}
    (hr : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) (ht : y (q 2)∈Ioo (-1:ℝ) 1)
    (pos : 0<N (q 2)) (dn : DifferentiableAt ℝ N (q 2)) (dy : DifferentiableAt ℝ y (q 2))
    (dφ : DifferentiableAt ℝ φ q) (winding : fderiv ℝ φ q (basisVector 1)=κ)
    (df : DifferentiableAt ℝ f (angularSphere q)) (vol : (jac f (angularSphere q)).det=1)
    (agree : f ∘ angularSphere =ᶠ[𝓝 q] angularSphere ∘ angularTransfer N y φ) :
    HasDerivAt y (1/(κ*(Real.sqrt (N (q 2)))^3)) (q 2) := by
  have j : jac (f ∘ angularSphere) q=jac (angularSphere ∘ angularTransfer N y φ) q := by
    ext i j; exact congrFun (DFunLike.congr_fun agree.fderiv_eq (basisVector j)) i
  have target : (angularTransfer N y φ q) 2∈Ioo (-1:ℝ) 1 := ht
  rw [jac_comp _ _ _ df ((angular_sphere_smooth hu).differentiableAt (by norm_num)),
    jac_comp _ _ _ ((angular_sphere_smooth target).differentiableAt (by norm_num)) (transfer_derivative pos dn dy dφ).differentiableAt] at j
  have det := congrArg Matrix.det j
  rw [det_mul,vol,one_mul,angular_sphere_determinant hu,det_mul,angular_sphere_determinant target,
    angular_transfer_determinant κ pos dn dy dφ winding] at det
  change (q 0)^2=(q 0*Real.sqrt (N (q 2)))^2*(Real.sqrt (N (q 2))*κ*deriv y (q 2)) at det
  have eq : deriv y (q 2)*(κ*Real.sqrt (N (q 2))^3)=1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (q 0)^2*(deriv y (q 2)*(κ*Real.sqrt (N (q 2))^3)-1)=0 from by linear_combination -det)).resolve_left (pow_ne_zero 2 hr.ne')
  have nz := right_ne_zero_of_mul_eq_one eq
  exact ((eq_div_iff nz).mpr eq) ▸ dy.hasDerivAt

end
end Ericksen.Plane
