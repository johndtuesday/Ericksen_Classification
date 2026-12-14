import Ericksen.PairedSpherePoisson

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A differentiable degree-zero scalar germ defined at its center is constant
there. The radial differential is only used at strictly interior segment points. -/
theorem radial_scalar_at_center {u : V → ℝ} {p : V}
    (law : ∀ᶠ x in 𝓝 p,DifferentiableAt ℝ u x ∧ fderiv ℝ u x (x-p)=0) :
    u =ᶠ[𝓝 p] fun _=>u p := by
  obtain ⟨R,hR,ball⟩:=Metric.mem_nhds_iff.mp law
  filter_upwards [Metric.ball_mem_nhds p hR] with x hx
  let v:=x-p
  let line:=fun t : ℝ=>p+t • v
  have inside {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : line t∈Metric.ball p R := by
    have nv : ‖v‖<R := by simpa [v,Metric.mem_ball,dist_eq_norm] using hx
    rw [Metric.mem_ball,dist_eq_norm];simp [line,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) nv
  have dl (t : ℝ) : HasDerivAt line v t := ((hasDerivAt_id' t).smul_const v).const_add p |>.congr_deriv (by simp)
  have der {t : ℝ} (ht : t∈Icc (0:ℝ) 1) := (ball (inside ht)).1.hasFDerivAt.comp_hasDerivAt t (dl t)
  obtain ⟨t,ht,sl⟩:=exists_deriv_eq_slope (u ∘ line) (by norm_num : (0:ℝ)<1)
    (fun s hs=>(der hs).continuousAt.continuousWithinAt) (fun s hs=>(der (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  have mem:=Ioo_subset_Icc_self ht
  have z:= (ball (inside mem)).2
  rw [show line t-p=t • v by simp [line],map_smul,smul_eq_mul] at z
  have nul:=(mul_eq_zero.mp z).resolve_left ht.1.ne'
  rw [(der mem).deriv,nul] at sl
  simpa [Function.comp_apply,line,v,sub_eq_zero,eq_comm] using sl

/-- A centered Euler law at the material center forces the placement to agree
with a single positive-determinant affine map on a neighborhood. -/
theorem pure_dilation_affine_at_center (c : Chart) (q : V)
    (law : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (x-c.base.coords)=placed c x-q) :
    affinePositive c := by
  apply affine_of_constant_gram c (M:=pullMetric (placed c) c.base.coords)
  have ent (i j : Fin 3) : (fun x=>pullMetric (placed c) x i j) =ᶠ[𝓝 c.base.coords]
      fun _=>pullMetric (placed c) c.base.coords i j := by
    apply radial_scalar_at_center
    filter_upwards [c.openSource.mem_nhds c.hasBase,eventually_eventually_nhds.mpr law] with x hx e
    have reg : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
    exact ⟨pullMetric_diff _ reg i j,congrArg (fun A : Mat=>A i j) (centered_gram_radial reg e)⟩
  have all : ∀ᶠ x in 𝓝 c.base.coords,∀ i j,pullMetric (placed c) x i j=pullMetric (placed c) c.base.coords i j :=
    eventually_all.mpr fun i=>eventually_all.mpr (ent i)
  exact all.mono fun x h=>funext fun i=>funext (h i)

/-- A radial eigenvector of a simple spatial strain has zero principal twist at
every regular mark. The radial derivative terms in the bracket cancel by symmetry. -/
theorem radial_eigenvector_zero_twist {d : V} (inj : Function.Injective d) {A T : V → Mat} {x q : V}
    (spec : spectralGerm d T A x) (nx : x≠q) {μ : ℝ}
    (eig : ∀ᶠ y in 𝓝 x,(T y).mulVec (y-q)=μ • (y-q)) :
    ∃ i,d i=μ ∧ principalTwist A i x=0 := by
  let w:=fun y : V=>(A y).transpose.mulVec (y-q)
  have diag : ∀ᶠ y in 𝓝 x,∀ j,d j*w y j=μ*w y j := by
    filter_upwards [spec,eig] with y sp e
    have h:=congrArg ((A y).transpose.mulVec ·) e
    change (A y).transpose.mulVec ((T y).mulVec (y-q))=(A y).transpose.mulVec (μ • (y-q)) at h
    rw [sp.2.1,BlockStress.conjugate,mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,sp.1,one_mul,←mulVec_mulVec,mulVec_smul] at h
    intro j;simpa [w,mulVec_diagonal] using congrFun h j
  have restore : (A x).mulVec (w x)=x-q := by simp [w,mulVec_mulVec,mul_eq_one_comm.mp spec.self_of_nhds.1]
  have nz : ∃ i,w x i≠0 := by
    by_contra! h
    rw [show w x=0 from funext h,mulVec_zero] at restore
    exact nx (sub_eq_zero.mp restore.symm)
  obtain ⟨i,wi⟩:=nz
  have val:=mul_right_cancel₀ wi (diag.self_of_nhds i)
  have van {j : Fin 3} (ne : j≠i) : (fun y=>w y j) =ᶠ[𝓝 x] fun _=>0 :=
    diag.mono fun y h=>(mul_eq_zero.mp (show (d j-μ)*w y j=0 by linarith only [h j,sub_mul (d j) μ (w y j)])).resolve_left
      (sub_ne_zero.mpr (fun e=>ne (inj (e.trans val.symm))))
  have base : w x=w x i • basisVector i := by
    funext j;by_cases h : j=i
    · subst j;simp [basisVector]
    · simp [basisVector,h,(van h).self_of_nhds]
  have proj {j : Fin 3} (ne : j≠i) (v : V) :
      dotProduct (x-q) (fderiv ℝ (principalColumn A j) x v)= -dotProduct v (principalColumn A j x) := by
    have dj : DifferentiableAt ℝ (principalColumn A j) x := differentiableAt_pi.mpr fun k=>by
      simpa only [principalColumn_apply] using (spec.self_of_nhds.2.2 k j).differentiableAt (by simp)
    have dK : HasFDerivAt (fun y : V=>y-q) (ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id _).sub_const _
    have e : (fun y=>dot (y-q) (principalColumn A j y)) =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [van ne] with y hy
      simpa [dot,w,Matrix.mulVec,dotProduct,principalColumn_apply,mul_comm] using hy
    have h:=Tilt.dot_derivative (fun _=>v) (fun y=>y-q) (principalColumn A j) dK.differentiableAt dj
    change fderiv ℝ (fun y=>dot (y-q) (principalColumn A j y)) x v=_ at h
    simp only [e.fderiv_eq,fderiv_const,Tilt.dir,dK.fderiv,ContinuousLinearMap.id_apply] at h
    change 0=dotProduct v (principalColumn A j x)+dotProduct (x-q) (fderiv ℝ (principalColumn A j) x v) at h
    linarith
  have nj : Spectrum.nextIndex i≠i := by fin_cases i <;> decide
  have nk : Spectrum.lastIndex i≠i := by fin_cases i <;> decide
  have b : dotProduct (x-q) (bracket (principalColumn A (Spectrum.nextIndex i)) (principalColumn A (Spectrum.lastIndex i)) x)=0 := by
    rw [bracket,dotProduct_sub,proj nk,proj nj,dotProduct_comm];ring
  rw [←restore,base,mulVec_smul,smul_dotProduct] at b
  exact ⟨i,val,(mul_eq_zero.mp b).resolve_left wi⟩

/-- A constant squared radius ratio and centered Euler matching imply that the
spatial radial field is an eigenfield, with that ratio as eigenvalue. -/
theorem constant_radius_spatial_eigen (c : Chart) (p q : V) (μ : ℝ)
    (law : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (x-p)=placed c x-q)
    (norm : ∀ᶠ x in 𝓝 c.base.coords,dot (placed c x-q) (placed c x-q)=μ*dot (x-p) (x-p)) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y).mulVec (y-q)=μ • (y-q) := by
  rw [←show map (placed c) (𝓝 c.base.coords)=𝓝 (placed c c.base.coords) from F3.place_map_nhds c c.hasBase]
  change ∀ᶠ x in 𝓝 c.base.coords,_
  filter_upwards [c.openSource.mem_nhds c.hasBase,law,eventually_eventually_nhds.mpr norm] with x hx eu eq
  let F:=placed c
  have df : DifferentiableAt ℝ F x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have dz:=df.hasFDerivAt.sub_const q
  have dx:HasFDerivAt (fun y : V=>y-p) (ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id _).sub_const p
  have tr : (jac F x).transpose.mulVec (F x-q)=μ • (x-p) := by
    ext i;let v:=basisVector i (n:=3)
    have h:=DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) eq) v
    have l:=Tilt.dot_derivative (fun _=>v) (fun z=>F z-q) (fun z=>F z-q) dz.differentiableAt dz.differentiableAt
    have k:=Tilt.dot_derivative (fun _=>v) (fun z=>z-p) (fun z=>z-p) dx.differentiableAt dx.differentiableAt
    have diff : DifferentiableAt ℝ (fun y : V=>dot (y-p) (y-p)) x :=
      DifferentiableAt.sum fun j _=>(differentiableAt_pi.mp dx.differentiableAt j).mul (differentiableAt_pi.mp dx.differentiableAt j)
    change fderiv ℝ (fun y=>dot (F y-q) (F y-q)) x v=fderiv ℝ (fun y : V=>μ*dot (y-p) (y-p)) x v at h
    rw [fderiv_const_mul diff,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
    change fderiv ℝ _ x v=_ at l k
    rw [l,k] at h
    simp only [Tilt.dir,dz.fderiv,dx.fderiv,ContinuousLinearMap.id_apply] at h
    have v1 : dot v (x-p)=(x-p) i := by simp [v,dot,basisVector]
    have v2 : dot (x-p) v=(x-p) i := (dotProduct_comm ..).trans v1
    rw [v1,v2,show dot (F x-q) (fderiv ℝ F x v)=dot (fderiv ℝ F x v) (F x-q) from dotProduct_comm ..] at h
    change dot (fderiv ℝ F x v) (F x-q)=μ*(x-p) i
    linarith
  change (gradient c.place (c.inverse (c.place ⟨x⟩)).coords*(gradient c.place (c.inverse (c.place ⟨x⟩)).coords).transpose).mulVec _=_
  rw [c.leftInv x hx]
  change (jac F x*(jac F x).transpose).mulVec (F x-q)=_
  rw [←mulVec_mulVec,tr,mulVec_smul,mat_action,eu]

/-- The constant-radius branch of the archived pure-dilation exclusion holds at
the original mark. If the spatial mark is the center then the chart is affine;
off the center the integrable principal planes are tangent to concentric spheres. -/
theorem constant_radius_loses_twist {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (p q : V) (μ : ℝ)
    (law : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (z-p)=placed f.chart z-q)
    (ratio : ∀ᶠ z in 𝓝 f.chart.base.coords,dot (placed f.chart z-q) (placed f.chart z-q)=μ*dot (z-p) (z-p)) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  have spec : spectralGerm d (spatialB f.chart) f.axes f.point:=f.frame.mono fun _ h=>h.2
  by_cases center : f.point=q
  · have rev:=(inverse_centered_euler f.chart p q law).self_of_nhds
    rw [show placed f.chart f.chart.base.coords=f.point from rfl,center,sub_self,map_zero,
      show inverseCoord f.chart q=f.chart.base.coords from by rw [←center];exact congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)] at rev
    have cp:=sub_eq_zero.mp rev.symm
    obtain ⟨M,cm⟩:=affine_spatial_strain_constant f.chart (pure_dilation_affine_at_center f.chart q (cp.symm ▸ law))
    exact ⟨0,constant_strain_zero_twists inj spec cm 0⟩
  · obtain ⟨i,_,z⟩:=radial_eigenvector_zero_twist inj spec center (constant_radius_spatial_eigen f.chart p q μ law ratio)
    exact ⟨i,z⟩

end
end Ericksen.Plane.Dilation
