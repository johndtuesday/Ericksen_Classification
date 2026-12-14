import Ericksen.AngularQuotientFlux

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The uncalibrated positive-radius flux density r R² ψᵢ. -/
def meridionalFluxDensity (R ψ : P → ℝ) (i : Fin 2) (y : P) := y 0*(R y)^2*partial₂ i ψ y

private theorem density_diff {R ψ : P → ℝ} {y : P} (rr : AnalyticAt ℝ R y) (rp : AnalyticAt ℝ ψ y) (i : Fin 2) :
    DifferentiableAt ℝ (meridionalFluxDensity R ψ i) y :=
  ((differentiableAt_apply (0 : Fin 2) y).mul (rr.differentiableAt.pow 2)).mul
    (((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).analyticAt _).comp rp.fderiv).differentiableAt

private theorem angular_partial {A : P → ℝ} {p : V} (h : DifferentiableAt ℝ A (radiusHeight p)) (j : Fin 3) :
    partialD j (A ∘ radiusHeight) p = fderiv ℝ A (radiusHeight p) (radiusHeight (basisVector j)) := by
  simp only [partialD,fderiv_comp p h radiusHeight.differentiableAt,radiusHeight.fderiv,ContinuousLinearMap.comp_apply]

/-- After differentiating the actual three flux components, the middle
one vanishes by angular independence. The factor κu retains its sign. -/
theorem angular_flux_divergence {R ψ : P → ℝ} {p : V} (κ u : ℝ) (hr : 0 < p 0)
    (rr : AnalyticAt ℝ R (radiusHeight p)) (rp : AnalyticAt ℝ ψ (radiusHeight p)) :
    vectorDiv (angularFlux R ψ κ u) p = κ*u*(partial₂ 0 (meridionalFluxDensity R ψ 0) (radiusHeight p) +
      partial₂ 1 (meridionalFluxDensity R ψ 1) (radiusHeight p)) := by
  let mid := fun y : P => κ^2*(R y)^2/y 0
  have dm : DifferentiableAt ℝ mid (radiusHeight p) := (((analyticAt_const.mul (rr.pow 2)).div
    ((ContinuousLinearMap.proj (0 : Fin 2) : P →L[ℝ] ℝ).analyticAt _) hr.ne') : AnalyticAt ℝ mid _).differentiableAt
  have x := ((density_diff rr rp 0).hasFDerivAt.const_mul (κ*u)).fderiv
  have z := ((density_diff rr rp 1).hasFDerivAt.const_mul (κ*u)).fderiv
  unfold vectorDiv
  rw [Fin.sum_univ_three]
  change partialD 0 ((fun y => κ*u*meridionalFluxDensity R ψ 0 y) ∘ radiusHeight) p+
    partialD 1 (mid ∘ radiusHeight) p+partialD 2 ((fun y => κ*u*meridionalFluxDensity R ψ 1 y) ∘ radiusHeight) p=_
  rw [angular_partial ((density_diff rr rp 0).const_mul _),angular_partial dm,
    angular_partial ((density_diff rr rp 1).const_mul _),x,z]
  have e0 : radiusHeight (basisVector 0) = basisVector 0 := by ext i; fin_cases i <;> rfl
  have e1 : radiusHeight (basisVector 1) = 0 := by ext i; fin_cases i <;> rfl
  have e2 : radiusHeight (basisVector 2) = basisVector 1 := by ext i; fin_cases i <;> rfl
  simp [e0,e1,e2,partial₂,mul_add]

/-- Suppressing the polar density r³ in the formal PDE gives the same
two physical flux densities rR²ψᵢ, times the scalar calibration T. -/
theorem weighted_source_density {R ψ : P → ℝ} {y : P} (T : ℝ) (hy : 0 < y 0)
    (rr : AnalyticAt ℝ R y) (rp : AnalyticAt ℝ ψ y) :
    weightedFluxDivergence (scalarQuotientMobility (fun z => T*(R z)^2/(z 0)^2)) ψ y =
      T*(partial₂ 0 (meridionalFluxDensity R ψ 0) y+partial₂ 1 (meridionalFluxDensity R ψ 1) y) := by
  let A := scalarQuotientMobility (fun z : P => T*(R z)^2/(z 0)^2)
  have eq (i : Fin 2) : (fun z : P => (z 0)^3*quotientFlux A ψ i z) =ᶠ[𝓝 y] fun z => T*meridionalFluxDensity R ψ i z := by
    filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.eventually (lt_mem_nhds hy)] with z hz
    fin_cases i <;> simp [A,quotientFlux,scalarQuotientMobility,Fin.sum_univ_two,meridionalFluxDensity,partial₂] <;> field_simp [hz.ne'] <;> ring
  unfold weightedFluxDivergence
  rw [Fin.sum_univ_two,(eq 0).fderiv_eq,(eq 1).fderiv_eq,
    ((density_diff rr rp 0).hasFDerivAt.const_mul T).fderiv,((density_diff rr rp 1).hasFDerivAt.const_mul T).fderiv]
  simp [partial₂,mul_add]

/-- The physical trace pressure of an incompressible chart supplies the
forward quotient source on the marked germ. The measured slope here is
per unit source angle; T/(κu) converts it to the chosen phase units. -/
theorem forward_source_from_incompressible {c : Chart} {q : V} {R Z ψ : P → ℝ} {κ u : ℝ}
    (inc : incompressible c) (hr : 0 < q 0) (mark : F3.source q=c.base.coords) (hκ : κ ≠ 0) (hu : u ≠ 0)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) (T : ℝ) :
    let k := T/(κ*u)*forceSlope (placed c) (axisRotation 1) c.base.coords
    ∀ᶠ y in 𝓝 (radiusHeight q), weightedFluxDivergence
      (scalarQuotientMobility (fun z => T*(R z)^2/(z 0)^2)) ψ y=k*y 0 := by
  let f := placed c
  let g := axisRotation 1
  let w := killingFlux (pullMetric f) g
  have reg (y : V) (hy : y∈c.source) : ContDiffAt ℝ 2 f y :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hy)).of_le (by decide)
  have df : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y := by
    rw [mark]; filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
    exact (reg y hy).differentiableAt (by norm_num)
  have nh : ∀ᶠ t in 𝓝 q, 0<t 0 := (continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hr)
  have law := rotation_intertwines_on_germ hr df (nh.mono fun p hp =>
    ⟨(rr (radiusHeight p) hp).differentiableAt,(rz (radiusHeight p) hp).differentiableAt,
      (rp (radiusHeight p) hp).differentiableAt⟩) agree
  obtain ⟨pressure,_,bal,_⟩ := metric_pressures_of_incompressible c inc
  have const := forceSlope_germ g (axisRotation κ) f (reg _ c.hasBase) (mark ▸ law) bal
  have src : ∀ᶠ p in 𝓝 q,F3.source p∈c.source :=
    (F3.source_smooth q).continuousAt.eventually (by rw [mark]; exact c.openSource.mem_nhds c.hasBase)
  have flux : piolaFlux F3.source w =ᶠ[𝓝 q] angularFlux R ψ κ u := by
    filter_upwards [nh,src,agree.eventuallyEq_nhds] with p hp hs eq
    exact piola_angular_flux_at hp ((reg _ hs).differentiableAt (by norm_num))
      (rr _ hp).differentiableAt (rz _ hp).differentiableAt (rp _ hp).differentiableAt eq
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
  let sec := fun y : P => (![y 0,q 1,y 1] : V)
  have sc : Continuous sec := by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_apply _ | exact continuous_const
  have base : sec (radiusHeight q)=q := by ext i; fin_cases i <;> rfl
  have pass : Tendsto sec (𝓝 (radiusHeight q)) (𝓝 q) := base ▸ sc.continuousAt.tendsto
  filter_upwards [pass.eventually eqDiv,pass.eventually nh] with y vel hy
  have proj : radiusHeight (sec y)=y := by ext i; fin_cases i <;> rfl
  have rr' : AnalyticAt ℝ R (radiusHeight (sec y)) := proj ▸ rr y hy
  have rp' : AnalyticAt ℝ ψ (radiusHeight (sec y)) := proj ▸ rp y hy
  rw [angular_flux_divergence κ u hy rr' rp',proj] at vel
  rw [weighted_source_density T hy (rr y hy) (rp y hy)]
  change κ*u*_ = y 0*forceSlope f g c.base.coords at vel
  change T*_ = T/(κ*u)*forceSlope f g c.base.coords*y 0
  field_simp [hκ,hu]
  linear_combination T*vel

end
end Ericksen.Plane.Meridian
