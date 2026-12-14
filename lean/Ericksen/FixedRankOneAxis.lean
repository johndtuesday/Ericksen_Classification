import Ericksen.RadialSphereConnection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Dividing a vector field by one nonvanishing component removes a
derivative proportional to the vector, for an arbitrary test direction. -/
theorem projective_axis_derivative (W : V → V) (j : Fin 3) (x h : V) (k : ℝ)
    (dw : DifferentiableAt ℝ W x) (nz : W x j≠0) (law : fderiv ℝ W x h=k • W x) :
    fderiv ℝ (fun y=>(W y j)⁻¹ • W y) x h=0 := by
  have dc:=differentiableAt_pi.mp dw j
  have ent : fderiv ℝ (fun y=>W y j) x h=k*W x j := by
    have test:=congrFun law j
    rw [fderiv_pi (differentiableAt_pi.mp dw)] at test;exact test
  have di:=((hasDerivAt_inv nz).comp_hasFDerivAt x dc.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>(W y j)⁻¹) x= _ at di
  rw [fderiv_smul (dc.inv nz) dw]
  ext i
  simp [di,ContinuousLinearMap.smulRight_apply,law,ent,smul_eq_mul,Pi.smul_apply]
  field_simp [nz]; ring

/-- In the nonconstant rank-one case the actual Euclidean axis-line
field admits a single fixed representative on a full Cartesian neighborhood. -/
theorem fixed_sphere_axis {F : V → V} (p q x : V) (S : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : ∀ᶠ z in 𝓝 x,materialSpherePoisson F p q S z)
    (transverse : along (sphereField (pullMetric F) p 1) (coneSpeed (pullMetric F) p) =ᶠ[𝓝 x] fun _=>0) :
    let T:=pullMetric F;let W:=sphereAxisLine T p
    ∃ j : Fin 3,W x j≠0 ∧ ∃ A : V,A j=1 ∧
      ∀ᶠ y in 𝓝 x,W y j≠0 ∧ W y=W y j • A ∧
        crossProduct (coneUnit p y) A=(W y j)⁻¹ • coneFrame T p y 2 := by
  intro T W
  let H:=fun z : V=>z-p;let X:=sphereField T p 0;let Y:=sphereField T p 1;let β:=sphereConnection T p 1
  have mt:=cone_pull_metric_regular reg
  have R:=cone_frame_regular T p x hr hv mt
  have nV:=R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)
  have nR:=(cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)
  have data : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ W y ∧ Tilt.dir H W y=0 ∧
      Tilt.dir X W y= -(β y) • W y ∧ Tilt.dir Y W y=0 := by
    filter_upwards [reg.eventually (by norm_num),eventually_eventually_nhds.mpr eu,eventually_eventually_nhds.mpr po,
      eventually_eventually_nhds.mpr transverse,nR,nV] with y rg law lap tv ry vy
    have e:=rank_one_sphere_connection p q y S ry vy rg law lap tv
    have m:=cone_pull_metric_regular rg
    have angular:=sphere_axis_line_jets T p y ry vy m e.1.self_of_nhds e.2.1 e.2.2
    have radial:=centered_sphere_radial_jets p q y ry vy rg law
    have rb:=sphere_connection_radial_zero p q y S ry vy rg law lap
    refine ⟨angular.1,?_,angular.2⟩
    have de:=(cone_radial_regular p y ry).2.differentiableAt (by decide)
    have dn:=((cone_frame_regular T p y ry vy m).2.2.2 1).differentiableAt (by decide)
    have db:=(sphere_connection_regular T p y ry vy m 1).2
    change fderiv ℝ (fun z=>coneFrame T p z 1-β z • coneUnit p z) y (H y)=0
    rw [fderiv_sub dn (db.smul de)]
    change Tilt.dir H (fun z=>coneFrame T p z 1) y-Tilt.dir H (fun z=>β z • coneUnit p z) y=0
    rw [Tilt.dir_smul H _ β db de,show along H β y=0 from rb,show Tilt.dir H (coneUnit p) y=0 from radial.2.2.1,
      show Tilt.dir H (fun z=>coneFrame T p z 1) y=0 from radial.2.2.2.1];simp
  have non : W x≠0:=by
    intro z;have t:=(sphere_axis_transverse T p x hr hv).1
    change dot (W x) _=1 at t;rw [z] at t;simp [dot] at t
  obtain ⟨j,nj⟩ : ∃ j,W x j≠0:=by by_contra! all;exact non (funext all)
  let A:=fun y=>(W y j)⁻¹ • W y
  have njg:= (differentiableAt_pi.mp data.self_of_nhds.1 j).continuousAt.eventually_ne nj
  have localJet : ∀ᶠ y in 𝓝 x,HasFDerivAt A (0 : V →L[ℝ] V) y := by
    filter_upwards [data,nR,nV,njg] with y d ry vy nz
    have da : DifferentiableAt ℝ A y:=((differentiableAt_pi.mp d.1 j).inv nz).smul d.1
    convert da.hasFDerivAt using 1
    symm
    apply ContinuousLinearMap.ext;intro h
    let B:=coneFrame T p y;let r:=coneRadius p y
    obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p y ry vy
    have z (i : Fin 3) : fderiv ℝ A y (r • B i)=0 := by
      fin_cases i
      · have sep : r • B 0=H y:=by change y=p+r • B 0 at pt;change _=y-p;rw [pt];abel
        change fderiv ℝ A y (r • B 0)=0
        rw [sep];exact projective_axis_derivative W j y (H y) 0 d.1 nz (by simpa using d.2.1)
      · exact projective_axis_derivative W j y (X y) _ d.1 nz d.2.2.1
      · exact projective_axis_derivative W j y (Y y) 0 d.1 nz (by simpa using d.2.2.2)
    have zz (i : Fin 3) : fderiv ℝ A y (B i)=0:=by
      have h:=z i;rw [map_smul] at h;exact (smul_eq_zero.mp h).resolve_left ry.ne'
    conv_lhs => rw [sphere_row_expansion B ort h]
    simp [map_add,map_smul,zz]
  have constant : A =ᶠ[𝓝 x] fun _=>A x:=by
    obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp localJet
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
      (fun z hz=>(sub hz).differentiableAt.differentiableWithinAt) (fun _ hz=>(sub hz).fderiv) hy (Metric.mem_ball_self hr)
  refine ⟨j,nj,A x,by simp [A,Pi.smul_apply,nj],?_⟩
  filter_upwards [constant,njg,nR,nV] with y eq ny ry vy
  rw [←eq]
  refine ⟨ny,by simp [A,smul_smul,ny],?_⟩
  change crossProduct (coneUnit p y) ((W y j)⁻¹ • W y)=_
  rw [map_smul];exact congrArg ((W y j)⁻¹ • ·) (sphere_axis_transverse T p y ry vy).2

end
end Ericksen.Plane.Dilation
