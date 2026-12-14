import Ericksen.AngularSpectralReading

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- Unit volume and fixed spatial trace give both readings on a quotient
germ; all regularity and all equalities here are local to the mark. -/
theorem quotient_readings_germ {c : Chart} {q : V} {R Z ψ : P → ℝ} {κ u τ : ℝ}
    (hr : 0<q 0) (mark : F3.source q=c.base.coords) (iso : isochoric c)
    (rr : ContDiffAt ℝ 1 R (radiusHeight q)) (rz : ContDiffAt ℝ 1 Z (radiusHeight q))
    (rp : ContDiffAt ℝ 1 ψ (radiusHeight q)) (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords,(spatialB c y).trace=τ) :
    ∀ᶠ y in 𝓝 (radiusHeight q),areaReading R Z κ y=y 0 ∧ traceReading R Z ψ κ u y=τ := by
  apply radius_height_germ (q:=q)
  have pr := radiusHeight.continuous.continuousAt (x:=q)
  filter_upwards [polar_volume_of_isochoric_germ iso mark agree,polar_trace_of_spatial_germ hr mark agree fixed,
    pr.eventually (rr.eventually (by norm_num)),pr.eventually (rz.eventually (by norm_num)),
    pr.eventually (rp.eventually (by norm_num))] with t det tr r z p
  exact ⟨(quotient_volume_reading κ u (r.differentiableAt le_rfl) (z.differentiableAt le_rfl) (p.differentiableAt le_rfl)).symm.trans det,
    (quotient_trace_reading κ u (r.differentiableAt le_rfl) (z.differentiableAt le_rfl) (p.differentiableAt le_rfl)).symm.trans tr⟩

/-- A height field whose Cartesian partials are locally constant is affine
on a neighborhood. The additive constant is fixed by the marked height. -/
theorem affine_height_of_local_partials {Z : P → ℝ} {x : P} {e b : ℝ}
    (reg : ContDiffAt ℝ 1 Z x) (partials : ∀ᶠ y in 𝓝 x, partial₂ 0 Z y=e ∧ partial₂ 1 Z y=b) :
    Z =ᶠ[𝓝 x] fun y => e*y 0+b*y 1+(Z x-e*x 0-b*x 1) := by
  let L : P →L[ℝ] ℝ := e • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1
  let F := fun y => Z y-L y
  have jet : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y ∧ fderiv ℝ F y=0 := by
    filter_upwards [reg.eventually (by norm_num),partials] with y dy h
    have d := (dy.differentiableAt le_rfl).hasFDerivAt.sub L.hasFDerivAt
    refine ⟨d.differentiableAt,?_⟩
    change fderiv ℝ (fun p => Z p-L p) y=0
    rw [d.fderiv,sub_eq_zero]
    apply ContinuousLinearMap.ext
    intro v
    have sum : v=v 0 • (basisVector 0 : P)+v 1 • basisVector 1 := by
      ext i;fin_cases i <;> simp [basisVector]
    conv_lhs => rw [sum,map_add,map_smul,map_smul]
    have z0 : fderiv ℝ Z y (basisVector 0)=e := h.1
    have z1 : fderiv ℝ Z y (basisVector 1)=b := h.2
    simp only [z0,z1,L,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul]; ring
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp jet
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have eq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (fun p hp => (sub hp).1.differentiableWithinAt) (fun p hp => (sub hp).2) hy (Metric.mem_ball_self hr)
  change F y=F x at eq
  simp only [F,L,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul] at eq
  linarith only [eq]

/-- With R=ar and phase constant, the signed area fixes Z_z; the trace
fixes Z_r² and continuity fixes its sign locally, including at Z_r=0. -/
theorem flat_phase_height_germ {R Z ψ : P → ℝ} {x : P} {κ u τ θ a : ℝ}
    (hx : 0<x 0) (rz : ContDiffAt ℝ 1 Z x)
    (rad : R =ᶠ[𝓝 x] fun y => a*y 0) (flat : ψ =ᶠ[𝓝 x] fun _ => θ)
    (readings : ∀ᶠ y in 𝓝 x,areaReading R Z κ y=y 0 ∧ traceReading R Z ψ κ u y=τ) :
    let b := (a^2*κ)⁻¹
    let e := partial₂ 0 Z x
    Z =ᶠ[𝓝 x] fun y => e*y 0+b*y 1+(Z x-e*x 0-b*x 1) := by
  let b := (a^2*κ)⁻¹
  let proj := (ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ)
  have jets : ∀ᶠ y in 𝓝 x, partial₂ 1 Z y=b ∧ (partial₂ 0 Z y)^2=τ-a^2-(a*κ)^2-b^2 := by
    filter_upwards [rad.eventuallyEq_nhds,flat.eventuallyEq_nhds,readings,
      (continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hx)] with y rad' flat' read hy
    have dr (j : Fin 2) : partial₂ j R y=a*(basisVector j : P) 0 := by
      unfold partial₂; rw [rad'.fderiv_eq]
      change fderiv ℝ (fun p => a*proj p) y (basisVector j)=_
      rw [(proj.hasFDerivAt.const_mul a).fderiv]; rfl
    have dp (j : Fin 2) : partial₂ j ψ y=0 := by simp [partial₂,flat'.fderiv_eq]
    have area := read.1
    simp only [areaReading,dr,rad'.self_of_nhds] at area
    simp [basisVector] at area
    have bz : partial₂ 1 Z y=b := by
      dsimp [b]; apply eq_inv_of_mul_eq_one_left
      apply mul_right_cancel₀ hy.ne'
      linear_combination area
    refine ⟨bz,?_⟩
    have t := read.2
    have ratio : a*y 0*κ/y 0=a*κ := by field_simp; ring
    simp [traceReading,dr,dp,rad'.self_of_nhds,bz,basisVector,ratio] at t
    linarith only [t]
  have ct : ContinuousAt (partial₂ 0 Z) x :=
    ((rz.fderiv_right (m:=0) (by norm_num)).clm_apply (contDiffAt_const (c:=(basisVector 0 : P)))).continuousAt
  have same : ∀ᶠ y in 𝓝 x,partial₂ 0 Z y=partial₂ 0 Z x := by
    let f := partial₂ 0 Z
    if z : f x=0 then
      filter_upwards [jets] with y hy
      have h := hy.2.trans jets.self_of_nhds.2.symm
      change (f y)^2=(f x)^2 at h
      simpa [f,z] using (show f y=f x by rw [z] at h ⊢; simpa using h)
    else
      have sep : f x≠ -f x := fun eq => z (by linarith only [eq])
      filter_upwards [ct.eventually (compl_singleton_mem_nhds sep),jets] with y hn hy
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hy.2.trans jets.self_of_nhds.2.symm)).resolve_right hn
  exact affine_height_of_local_partials rz (same.and (jets.mono fun _ h => h.1))
end
end Ericksen.Plane.Meridian
