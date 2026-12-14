import Ericksen.QuotientChartReadings

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase RadialLift Cartesian Matrix
noncomputable section

private abbrev πr := (ContinuousLinearMap.proj (0 : Fin 2) : P →L[ℝ] ℝ)

private theorem analytic_partial {f : P → ℝ} {y : P} (a : AnalyticAt ℝ f y) (i : Fin 2) :
    AnalyticAt ℝ (partial₂ i f) y :=
  ((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).analyticAt _).comp a.fderiv

private theorem connected_half_plane : IsPreconnected {y : P | 0 < y 0} :=
  (convex_halfSpace_gt (f := fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).isPreconnected

/-- The area and trace readings use only analytic first jets away from
the axis. -/
theorem analytic_area_and_trace {R Z ψ : P → ℝ} {y : P} (hy : 0 < y 0)
    (rr : AnalyticAt ℝ R y) (rz : AnalyticAt ℝ Z y) (rp : AnalyticAt ℝ ψ y) (κ u : ℝ) :
    AnalyticAt ℝ (areaReading R Z κ) y ∧ AnalyticAt ℝ (traceReading R Z ψ κ u) y := by
  have ar := analytic_partial rr
  have az := analytic_partial rz
  have ap := analytic_partial rp
  constructor
  · exact (analyticAt_const.mul rr).mul (((ar 0).mul (az 1)).sub ((ar 1).mul (az 0)))
  · exact ((((((ar 0).pow 2).add ((ar 1).pow 2)).add
      (((rr.mul analyticAt_const).div (πr.analyticAt _) hy.ne').pow 2)).add
      (((rr.mul analyticAt_const).pow 2).mul (((ap 0).pow 2).add ((ap 1).pow 2)))).add
      ((az 0).pow 2)).add ((az 1).pow 2)

/-- Continue the local measured signed volume and the local spatial
first invariant on the connected analytic quotient. Agreement with the
physical placement is required only near one regular polar mark. -/
theorem global_readings_of_chart_germ {c : Chart} {q : V} {R Z ψ : P → ℝ} {κ u τ : ℝ}
    (hr : 0 < q 0) (mark : F3.source q=c.base.coords) (iso : isochoric c)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).trace=τ) :
    ∀ y : P, 0 < y 0 → areaReading R Z κ y=y 0 ∧ traceReading R Z ψ κ u y=τ := by
  let x := radiusHeight q
  have hx : 0 < x 0 := hr
  let sec := fun y : P => (![y 0,q 1,y 1] : V)
  have cs : Continuous sec := by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_apply _ | exact continuous_const
  have base : sec x=q := by ext i; fin_cases i <;> rfl
  have proj (y : P) : radiusHeight (sec y)=y := by ext i; fin_cases i <;> rfl
  have det := polar_volume_of_isochoric_germ iso mark agree
  have trc := polar_trace_of_spatial_germ hr mark agree fixed
  have secRead : ∀ᶠ y in 𝓝 x, areaReading R Z κ y=y 0 ∧ traceReading R Z ψ κ u y=τ := by
    have line : Tendsto sec (𝓝 x) (𝓝 q) := base ▸ cs.continuousAt.tendsto
    filter_upwards [line.eventually det,line.eventually trc,πr.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hd ht hy
    have hp : 0 < (radiusHeight (sec y)) 0 := proj y ▸ hy
    have dR := (rr _ hp).differentiableAt
    have dZ := (rz _ hp).differentiableAt
    have dψ := (rp _ hp).differentiableAt
    have a := (quotient_volume_reading κ u dR dZ dψ).symm.trans hd
    have t := (quotient_trace_reading κ u dR dZ dψ).symm.trans ht
    simpa only [proj] using And.intro a t
  have analyt (y : P) (hy : 0 < y 0) := analytic_area_and_trace hy (rr y hy) (rz y hy) (rp y hy) κ u
  have a : AnalyticOnNhd ℝ (areaReading R Z κ) {y | 0 < y 0} := fun y hy => (analyt y hy).1
  have t : AnalyticOnNhd ℝ (traceReading R Z ψ κ u) {y | 0 < y 0} := fun y hy => (analyt y hy).2
  intro y hy
  exact ⟨a.eqOn_of_preconnected_of_eventuallyEq (fun z _ => πr.analyticAt z) connected_half_plane hx
    (secRead.mono fun _ h => h.1) hy,t.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const connected_half_plane hx
    (secRead.mono fun _ h => h.2) hy⟩

/-- The analytic scalar forward pressure equation continues from any
off-axis open subpatch; its slope has the same sign and value globally. -/
theorem forward_source_of_germ {R ψ : P → ℝ} {T k : ℝ} {x : P} (hx : 0 < x 0)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (source : ∀ᶠ y in 𝓝 x, weightedFluxDivergence
      (scalarQuotientMobility (fun z => T*(R z)^2/(z 0)^2)) ψ y=k*y 0) :
    ∀ y : P, 0 < y 0 → weightedFluxDivergence
      (scalarQuotientMobility (fun z => T*(R z)^2/(z 0)^2)) ψ y=k*y 0 := by
  let a := fun z : P => T*(R z)^2/(z 0)^2
  have flux (i : Fin 2) : (fun y => quotientFlux (scalarQuotientMobility a) ψ i y) =
      fun y => a y*partial₂ i ψ y := by
    funext y; fin_cases i <;> simp [quotientFlux,scalarQuotientMobility,partial₂,Fin.sum_univ_two]
  have row (i : Fin 2) (y : P) (hy : 0 < y 0) :
      AnalyticAt ℝ (fun z : P => (z 0)^3*quotientFlux (scalarQuotientMobility a) ψ i z) y := by
    have aa : AnalyticAt ℝ a y := (analyticAt_const.mul ((rr y hy).pow 2)).div ((πr.analyticAt y).pow 2) (pow_ne_zero 2 hy.ne')
    simp_rw [show ∀ z, quotientFlux (scalarQuotientMobility a) ψ i z=a z*partial₂ i ψ z from congrFun (flux i)]
    exact ((πr.analyticAt y).pow 3).mul (aa.mul (analytic_partial (rp y hy) i))
  have lhs : AnalyticOnNhd ℝ (weightedFluxDivergence (scalarQuotientMobility a) ψ) {y | 0 < y 0} := by
    intro y hy
    change AnalyticAt ℝ (fun t : P => ∑ i : Fin 2, fderiv ℝ (fun z : P => (z 0)^3*quotientFlux (scalarQuotientMobility a) ψ i z) t (basisVector i)) y
    simp only [Fin.sum_univ_two]
    exact (analytic_partial (row 0 y hy) 0).add (analytic_partial (row 1 y hy) 1)
  exact fun _ hy => lhs.eqOn_of_preconnected_of_eventuallyEq (fun y _ => analyticAt_const.mul (πr.analyticAt y))
    connected_half_plane hx source hy

end
end Ericksen.Plane.Meridian
