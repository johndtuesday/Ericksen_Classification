import Ericksen.CalibratedLongitude

namespace Ericksen.Plane
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix Meridian
open scoped ContDiff
noncomputable section

/-- The two Cartesian meridian partials of a twice differentiable phase
are differentiable at its mark. -/
theorem longitude_partial_diff {ψ : P → ℝ} {y : P} (rp : ContDiffAt ℝ 2 ψ y) (i : Fin 2) :
    DifferentiableAt ℝ (partial₂ i ψ) y :=
  ((rp.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private theorem local_density_diff {R ψ : P → ℝ} {y : P} (rr : DifferentiableAt ℝ R y) (rp : ContDiffAt ℝ 2 ψ y) (i : Fin 2) :
    DifferentiableAt ℝ (meridionalFluxDensity R ψ i) y :=
  ((differentiableAt_apply (0 : Fin 2) y).mul (rr.pow 2)).mul (longitude_partial_diff rp i)

private theorem angular_partial {A : P → ℝ} {p : V} (h : DifferentiableAt ℝ A (radiusHeight p)) (j : Fin 3) :
    partialD j (A ∘ radiusHeight) p = fderiv ℝ A (radiusHeight p) (radiusHeight (basisVector j)) := by
  simp only [partialD,fderiv_comp p h radiusHeight.differentiableAt,radiusHeight.fderiv,ContinuousLinearMap.comp_apply]

/-- After differentiating the actual three flux components, the middle
one vanishes by angular independence. The factor κu retains its sign. -/
theorem local_angular_flux_divergence {R ψ : P → ℝ} {p : V} (κ u : ℝ) (hr : 0 < p 0)
    (rr : DifferentiableAt ℝ R (radiusHeight p)) (rp : ContDiffAt ℝ 2 ψ (radiusHeight p)) :
    vectorDiv (angularFlux R ψ κ u) p = κ*u*(partial₂ 0 (meridionalFluxDensity R ψ 0) (radiusHeight p) +
      partial₂ 1 (meridionalFluxDensity R ψ 1) (radiusHeight p)) := by
  let mid := fun y : P => κ^2*(R y)^2/y 0
  have pr : DifferentiableAt ℝ (fun y : P => y 0) (radiusHeight p) := differentiableAt_apply 0 _
  have inverse := (hasDerivAt_inv (show (radiusHeight p) 0≠0 from hr.ne')).comp_hasFDerivAt (radiusHeight p) pr.hasFDerivAt
  have dm : DifferentiableAt ℝ mid (radiusHeight p) := by
    simpa only [mid,div_eq_mul_inv,Function.comp_def] using ((rr.pow 2).const_mul (κ^2)).mul inverse.differentiableAt
  have x := ((local_density_diff rr rp 0).hasFDerivAt.const_mul (κ*u)).fderiv
  have z := ((local_density_diff rr rp 1).hasFDerivAt.const_mul (κ*u)).fderiv
  unfold vectorDiv
  rw [Fin.sum_univ_three]
  change partialD 0 ((fun y => κ*u*meridionalFluxDensity R ψ 0 y) ∘ radiusHeight) p+
    partialD 1 (mid ∘ radiusHeight) p+partialD 2 ((fun y => κ*u*meridionalFluxDensity R ψ 1 y) ∘ radiusHeight) p=_
  rw [angular_partial ((local_density_diff rr rp 0).const_mul _),angular_partial dm,
    angular_partial ((local_density_diff rr rp 1).const_mul _),x,z]
  have e0 : radiusHeight (basisVector 0) = basisVector 0 := by ext i; fin_cases i <;> rfl
  have e1 : radiusHeight (basisVector 1) = 0 := by ext i; fin_cases i <;> rfl
  have e2 : radiusHeight (basisVector 2) = basisVector 1 := by ext i; fin_cases i <;> rfl
  simp [e0,e1,e2,partial₂,mul_add]

/-- Local physical pressure balance determines the divergence of the
angular flux for the actual phase. Only twice differentiable local
longitude and the marked rotation match are used. -/
theorem calibrated_pressure_divergence {d : V} {G : P → P} {k a b : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (hp : 0<p 0) {ψ : P → ℝ} (cp : ContDiffAt ℝ 2 ψ p)
    (agree : placed m.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding p)]
      quotientPlacement (fun y => a*y 0) (fun y => b*y 1) ψ k 1) :
    let K := forceSlope (placed m.frame.chart) (axisRotation 1) m.frame.chart.base.coords
    ∀ᶠ y in 𝓝 p,k*(partial₂ 0 (meridionalFluxDensity (fun z => a*z 0) ψ 0) y+
      partial₂ 1 (meridionalFluxDensity (fun z => a*z 0) ψ 1) y)=y 0*K := by
  intro K
  let c := m.frame.chart
  let q := meridianEmbedding p
  let R := fun y : P => a*y 0
  let Z := fun y : P => b*y 1
  let f := placed c
  let g := axisRotation 1
  let w := killingFlux (pullMetric f) g
  let κ := k
  let u := (1:ℝ)
  have mark : F3.source q=c.base.coords := (source_meridian_section p).trans m.mark.symm
  have reg (y : V) (hy : y∈c.source) : ContDiffAt ℝ 2 f y :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hy)).of_le (by decide)
  have nh : ∀ᶠ t in 𝓝 q,0<t 0 := (continuousAt_apply (x:=q) (i:=0)).eventually (lt_mem_nhds hp)
  have ph : ∀ᶠ t in 𝓝 q,ContDiffAt ℝ 2 ψ (radiusHeight t) :=
    radiusHeight.continuous.continuousAt.eventually ((radius_height_meridian p).symm ▸ cp.eventually (by norm_num))
  obtain ⟨pressure,_,bal,_⟩ := metric_pressures_of_incompressible c m.frame.inc
  have dgerm : ∀ᶠ z in 𝓝 c.base.coords,DifferentiableAt ℝ f z := by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with z hz; exact (reg z hz).differentiableAt (by norm_num)
  have const := forceSlope_germ g (axisRotation k) f (reg _ c.hasBase) (dgerm.and m.rotation) bal
  have src : ∀ᶠ p in 𝓝 q,F3.source p∈c.source :=
    (F3.source_smooth q).continuousAt.eventually (by rw [mark]; exact c.openSource.mem_nhds c.hasBase)
  have flux : piolaFlux F3.source w =ᶠ[𝓝 q] angularFlux R ψ κ u := by
    filter_upwards [nh,src,agree.eventuallyEq_nhds,ph] with p hp hs eq sp
    exact piola_angular_flux_at hp ((reg _ hs).differentiableAt (by norm_num))
      ((differentiableAt_apply _ _).const_mul a) ((differentiableAt_apply _ _).const_mul b) (sp.differentiableAt (by norm_num)) eq
  have eqDiv : ∀ᶠ p in 𝓝 q, vectorDiv (angularFlux R ψ κ u) p =
      p 0*forceSlope f g c.base.coords := by
    filter_upwards [src,flux.eventuallyEq_nhds,
      (F3.source_smooth q).continuousAt.eventually (mark ▸ const)] with p hs eq val
    have entries := pullMetric_diff f (reg _ hs)
    have dg : DifferentiableAt ℝ g.field (F3.source p) := by
      have d : HasFDerivAt g.field g.rotation (F3.source p) := by
        change HasFDerivAt (fun z : V => (0 : ℝ) • z + g.rotation z + g.translation) g.rotation (F3.source p)
        simpa only [Generator.field,zero_smul,zero_add] using (g.rotation.hasFDerivAt (x := F3.source p)).add_const g.translation
      exact d.differentiableAt
    have dw : DifferentiableAt ℝ w (F3.source p) := by
      apply differentiableAt_pi.mpr; intro i
      change DifferentiableAt ℝ (fun y => ∑ j, pullMetric f y i j*g.field y j) _
      exact DifferentiableAt.sum fun j _ => (entries i j).mul (differentiableAt_pi.mp dg j)
    have cons := piola_divergence (cylinder_smooth p) dw
    have div := killing_flux_div (pullMetric f) g entries (Filter.Eventually.of_forall fun y i j => by
      change ((chartJac f y).transpose*(chartJac f y)) i j = _
      simp only [pullMetric,mul_apply,transpose_apply,mul_comm])
    have de : (chartJac F3.source p).det = p 0 := by
      rw [chartJac_eq ((F3.source_smooth p).differentiableAt le_rfl),F3.source_jac,det_mul,F3.rotation_det]
      simp [F3.scaleColumns,det_fin_three]
    rw [de,show vectorDiv w (F3.source p)=forceSlope f g (F3.source p) from div,val] at cons
    rw [mark] at cons
    refine Eq.trans ?_ cons
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector i)) (eq.symm.fun_comp (fun v : V => v i)).fderiv_eq
  filter_upwards [meridianEmbedding.continuous.continuousAt.eventually eqDiv,cp.eventually (by norm_num),
    (continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp)] with y eq cy hy
  have db : DifferentiableAt ℝ R (radiusHeight (meridianEmbedding y)) := (differentiableAt_apply (0:Fin 2) (radiusHeight (meridianEmbedding y))).const_mul a
  rw [local_angular_flux_divergence κ u hy db ((radius_height_meridian y).symm ▸ cy),radius_height_meridian] at eq
  simpa only [κ,u,mul_one] using eq

end
end Ericksen.Plane
