import Ericksen.CenteredStrainRays

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Directional derivatives of the homogeneous spherical observations along
the Euler field. The angular step field has weight one. -/
theorem centered_sphere_radial_jets {F : V → V} (p q x : V)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) :
    let T:=pullMetric F;let H:=fun z : V=>z-p;let X:=sphereField T p 0
    along H (coneReading T p) x=0 ∧ along H (coneSpeed T p) x=0 ∧ Tilt.dir H (coneUnit p) x=0 ∧
      Tilt.dir H (fun z=>coneFrame T p z 1) x=0 ∧ Tilt.dir H X x=X x := by
  intro T H X
  let path:=fun t : ℝ=>p+t • (x-p)
  have p1 : path 1=x:=by simp [path]
  have dp : HasDerivAt path (x-p) 1:=by simpa [path] using ((hasDerivAt_id (1:ℝ)).smul_const (x-p)).const_add p
  have chain {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (v : V → W) (dv : DifferentiableAt ℝ v x) :
      HasDerivAt (fun t=>v (path t)) (fderiv ℝ v x (H x)) 1 := by
    have dx : DifferentiableAt ℝ v (path 1):=p1 ▸ dv
    have d:=dx.hasFDerivAt.comp_hasDerivAt 1 dp;rw [p1] at d;exact d
  have fixed {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (v : V → W) (dv : DifferentiableAt ℝ v x)
      (law : (fun t=>v (path t)) =ᶠ[𝓝 1] fun _=>v x) : fderiv ℝ v x (H x)=0 :=
    (chain v dv).unique ((hasDerivAt_const 1 _).congr_of_eventuallyEq law)
  have data:=centered_sphere_ray_data p q x hr hv reg eu
  have R:=cone_frame_regular T p x hr hv (cone_pull_metric_regular reg)
  refine ⟨fixed _ (R.1.differentiableAt (by decide)) (data.mono fun _ h=>h.2.1),
    fixed _ (R.2.2.1.differentiableAt (by decide)) (data.mono fun _ h=>h.2.2.1),
    fixed _ ((cone_radial_regular p x hr).2.differentiableAt (by decide)) (data.mono fun _ h=>h.1),
    fixed _ ((R.2.2.2 1).differentiableAt (by decide)) (data.mono fun _ h=>h.2.2.2.1),?_⟩
  exact (chain X (sphere_connection_regular T p x hr hv (cone_pull_metric_regular reg) 0).1).unique
    ((by simpa using (hasDerivAt_id (1:ℝ)).smul_const (X x) : HasDerivAt (fun t : ℝ=>t • X x) (X x) 1).congr_of_eventuallyEq
      (data.mono fun _ h=>h.2.2.2.2))

/-- Centered homogeneity and the spherical Poisson equation make the second
connection coefficient radial-scale invariant to first order. -/
theorem sphere_connection_radial_zero {F : V → V} (p q x : V) (S : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : ∀ᶠ z in 𝓝 x,materialSpherePoisson F p q S z) :
    along (fun z=>z-p) (sphereConnection (pullMetric F) p 1) x=0 := by
  let T:=pullMetric F;let H:=fun z : V=>z-p;let X:=sphereField T p 0
  let β:=sphereConnection T p 1;let v:=coneSpeed T p;let u:=coneReading T p;let P:=fun z=>S-6*u z
  have R:=cone_frame_regular T p x hr hv (cone_pull_metric_regular reg)
  have st:=centered_sphere_radial_jets p q x hr hv reg eu
  have base : ∀ᶠ z in 𝓝 x,along H v z=0 ∧ along X v z=P z-v z*β z := by
    filter_upwards [reg.eventually (by norm_num),eventually_eventually_nhds.mpr eu,po,
      (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
      R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with z rz ez law rpos vpos
    exact ⟨(centered_sphere_radial_jets p q z rpos vpos rz ez).2.1,(physical_sphere_connection p q z S rpos vpos rz ez law).2⟩
  have dh : HasFDerivAt H (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id _).sub_const _
  have bx : bracket H X x=0:=by
    change Tilt.dir H X x-fderiv ℝ H x (X x)=0
    rw [show Tilt.dir H X x=X x from st.2.2.2.2,dh.fderiv];simp
  have comm:=commutes_on_scalar H X v x R.2.2.1 dh.differentiableAt (sphere_connection_regular T p x hr hv (cone_pull_metric_regular reg) 0).1
  have zv : along H v =ᶠ[𝓝 x] fun _=>0 := base.mono fun _ h=>h.1
  have xz : along X (along H v) x=0:=by simp [along,zv.fderiv_eq]
  rw [bx,map_zero,xz,sub_zero] at comm
  have dv:=R.2.2.1.differentiableAt (by decide)
  have du:=R.1.differentiableAt (by decide)
  have db:=(sphere_connection_regular T p x hr hv (cone_pull_metric_regular reg) 1).2
  have dP : DifferentiableAt ℝ P x:=(differentiableAt_const S).sub ((differentiableAt_const (6:ℝ)).mul du)
  have zp : along H P x=0 := by
    change fderiv ℝ (fun z=>S-6*u z) x (H x)=_
    rw [fderiv_const_sub,fderiv_const_mul du]
    change -(6*along H u x)=0;rw [show along H u x=0 from st.1];simp
  rw [Tilt.along_eq (base.mono fun _ h=>h.2)] at comm
  change fderiv ℝ (fun z=>P z-v z*β z) x (H x)=0 at comm
  rw [fderiv_sub dP (dv.mul db)] at comm
  change along H P x-along H (fun z=>v z*β z) x=0 at comm
  rw [zp,Tilt.along_product H dv db,show along H v x=0 from st.2.1] at comm
  exact (mul_eq_zero.mp (show v x*along H β x=0 by linarith)).resolve_left hv.ne'

end
end Ericksen.Plane.Dilation
