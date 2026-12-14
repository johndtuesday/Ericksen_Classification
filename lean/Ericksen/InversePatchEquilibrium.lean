import Ericksen.PhysicalInverseGerms
import Ericksen.FiniteChartGerms

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

private theorem analytic_adj_entry {A : V → Mat} {y : V}
    (a : ∀ i j, AnalyticAt ℝ (fun z => A z i j) y) (i j : Fin 3) :
    AnalyticAt ℝ (fun z => (A z).adjugate i j) y := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_two,Matrix.submatrix_apply]
  fun_prop (disch := exact a _ _)

/-- Analyticity of both physical stress tensors written in inverse coordinates,
entry by entry, on the analytic inverse development. -/
theorem inverse_stress_analytic {F : V → V} {y : V} (a : AnalyticAt ℝ F y) (i j : Fin 3) :
    AnalyticAt ℝ (fun z => inverseStrain F z i j) y ∧
    AnalyticAt ℝ (fun z => (inverseStrain F z).adjugate i j) y := by
  have J (k l : Fin 3) : AnalyticAt ℝ (fun z => jac F z k l) y := by
    have e : AnalyticAt ℝ (fun z => fderiv ℝ F z (basisVector l)) y :=
      ((ContinuousLinearMap.apply ℝ V (basisVector l : V)).analyticAt _).comp a.fderiv
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) k).analyticAt _).comp e
  have B (k l : Fin 3) : AnalyticAt ℝ (fun z => inverseStrain F z k l) y :=
    Finset.univ.analyticAt_sum fun m _ => (analytic_adj_entry J k m).mul (analytic_adj_entry J l m)
  exact ⟨B i j, analytic_adj_entry B i j⟩

/-- Actual strain near the mark is recovered from the analytic inverse development. -/
theorem InverseFramePatch.strain_germ {d r} {g : BasedFrame d} (p : InverseFramePatch g r) :
    inverseStrain p.inverse =ᶠ[𝓝 g.point] spatialB g.chart := by
  filter_upwards [p.agrees.fderiv (𝕜 := ℝ),inverse_strain_germ g.chart g.inc.1] with y der h
  have e : jac p.inverse y=jac (inverseCoord g.chart) y :=
    congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) der
  exact (congrArg (fun A : Mat => A.adjugate*A.adjugate.transpose) e).trans h.2

/-- The original proper orthogonal eigenframe and its ordered fixed principal
values satisfy the spectral equations at every point of the physical ball. -/
theorem InverseFramePatch.spectrum {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    {y} (hy : y∈ball g.point r) :
    (p.axes y).det=1 ∧ (p.axes y).transpose*p.axes y=1 ∧
    inverseStrain p.inverse y=BlockStress.conjugate (p.axes y) (diagonal d) := by
  let U := ball g.point r
  have pass {f h : V → ℝ} (a : AnalyticOnNhd ℝ f U) (b : AnalyticOnNhd ℝ h U)
      (eq : f =ᶠ[𝓝 g.point] h) := a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected (mem_ball_self pr) eq hy
  have near : ∀ᶠ z in 𝓝 g.point, (p.axes z).det=1 ∧ (p.axes z).transpose*p.axes z=1 ∧
      inverseStrain p.inverse z=BlockStress.conjugate (p.axes z) (diagonal d) := by
    filter_upwards [g.frame,p.axes_agree,p.strain_germ] with z h a b
    rw [a,b]; exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine ⟨pass (f := fun z => (p.axes z).det) (h := fun _ => 1)
    (fun z hz => det_analytic_of_entries (fun i j => p.axes_analytic i j z hz)) analyticOnNhd_const (near.mono fun _ h => h.1),?_,?_⟩
  · ext i j
    refine pass (f := fun z => ((p.axes z).transpose*p.axes z) i j) (h := fun _ => (1:Mat) i j) ?_ analyticOnNhd_const ?_
    · exact fun z hz => Finset.univ.analyticAt_sum fun k _ => (p.axes_analytic k i z hz).mul (p.axes_analytic k j z hz)
    · exact near.mono fun _ h => congrFun (congrFun h.2.1 i) j
  · ext i j
    apply pass (f := fun z => inverseStrain p.inverse z i j) (h := fun z => BlockStress.conjugate (p.axes z) (diagonal d) i j)
    · exact fun z hz => (inverse_stress_analytic (p.analytic z hz) i j).1
    · exact fun z hz => Finset.univ.analyticAt_sum fun k _ => (Finset.univ.analyticAt_sum fun l _ =>
        (p.axes_analytic i l z hz).mul (analyticAt_const (v := diagonal d l k))).mul (p.axes_analytic j k z hz)
    · exact near.mono fun _ h => congrFun (congrFun h.2.2 i) j

/-- Pressure balance is a property of the stress germ at the marked point. -/
theorem pressure_of_stress_germ {A B : V → Mat} {p : V → ℝ} {y : V} (eq : A =ᶠ[𝓝 y] B)
    (hp : pressureBalances B p y) : pressureBalances A p y := by
  filter_upwards [hp,eventually_eventually_nhds.mpr eq] with z h e
  exact ⟨h.1,fun i => (congrFun (divergence_of_germ e) i).trans (h.2 i)⟩

/-- One actual pressure germ of an entrywise analytic stress on a connected open
set yields a local pressure witness at each point of the set. -/
theorem continue_stress_pressure {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    {A : V → Mat} (a : ∀ i j,AnalyticOnNhd ℝ (fun z => A z i j) U) {x : V} (hx : x∈U)
    {p : V → ℝ} (hp : pressureBalances A p x) {y} (hy : y∈U) :
    ∃ q, pressureBalances A q y := by
  have reg : AnalyticOnNhd ℝ (forceForm A) U := by
    intro z hz
    have div (i : Fin 3) : AnalyticAt ℝ (fun w => divergence A w i) z :=
      Finset.univ.analyticAt_sum fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (basisVector j : V)).analyticAt _).comp (a i j z hz).fderiv
    exact Finset.univ.analyticAt_sum (fun i _ => (div i).smul analyticAt_const)
  obtain ⟨q,hq⟩ := analytic_local_primitives op conn reg hx ((pressure_iff_primitive _ _ _).mp hp) y hy
  exact ⟨q,(pressure_iff_primitive _ _ _).mpr hq⟩

/-- Both original linear trial stresses have pressure witnesses at each point
of the common physical ball, obtained from their actual marked pressure germs. -/
theorem InverseFramePatch.pressures {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    {y} (hy : y∈ball g.point r) :
    ∃ a b, pressureBalances (inverseStrain p.inverse) a y ∧
      pressureBalances (fun z => (inverseStrain p.inverse z).adjugate) b y := by
  obtain ⟨a,b,ha,hb⟩ := Spectrum.linear_pressures g.chart g.inc
  have one := pressure_of_stress_germ p.strain_germ ha
  have two := pressure_of_stress_germ (p.strain_germ.mono (fun _ e => congrArg Matrix.adjugate e)) hb
  obtain ⟨u,hu⟩ := continue_stress_pressure isOpen_ball (convex_ball _ _).isPreconnected
    (fun i j z hz => (inverse_stress_analytic (p.analytic z hz) i j).1) (mem_ball_self pr) one hy
  obtain ⟨v,hv⟩ := continue_stress_pressure isOpen_ball (convex_ball _ _).isPreconnected
    (fun i j z hz => (inverse_stress_analytic (p.analytic z hz) i j).2) (mem_ball_self pr) two hy
  exact ⟨u,v,hu,hv⟩

/-- Each point of the common physical ball is the mark of an actual universally
incompressible chart with this inverse, these axes, and an analytic forward placement. -/
theorem InverseFramePatch.frame_at {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    {y} (hy : y∈ball g.point r) :
    ∃ h : BasedFrame d, h.point=y ∧ h.chart.base.coords=p.inverse y ∧
      h.chart.target⊆ball g.point r ∧ inverseCoord h.chart=p.inverse ∧ h.axes=p.axes ∧
      AnalyticOnNhd ℝ (placed h.chart) h.chart.source := by
  obtain ⟨c,mark,src,sub,inv,vol,der,an⟩ := chart_of_analytic_inverse isOpen_ball p.inverse p.analytic p.volume hy
  have base : (c.place c.base).coords∈c.target := c.mapsTo _ c.hasBase
  have str (z) (hz : z∈c.target) : spatialB c z=inverseStrain p.inverse z := by
    change gradient c.place (inverseCoord c z) * (gradient c.place (inverseCoord c z)).transpose=_
    rw [inv,der _ hz]; rfl
  have st : spatialB c =ᶠ[𝓝 (c.place c.base).coords] inverseStrain p.inverse :=
    Filter.mem_of_superset (c.openTarget.mem_nhds base) str
  have fr (z) (hz : z∈c.target) := p.spectrum pr (sub hz)
  have pair : ∀ᶠ z in 𝓝 (c.place c.base).coords, tracePair (spatialB c z)=tracePair (diagonal d) := by
    filter_upwards [c.openTarget.mem_nhds base] with z hz
    rw [str z hz,(fr z hz).2.2,BlockStress.pair_conj _ _ (fr z hz).2.1]
  obtain ⟨a,b,ha,hb⟩ := p.pressures pr (sub base)
  have inc := incompressible_of_fixed_pair_pressures c ⟨c.source,c.openSource,c.hasBase,Subset.rfl,vol⟩ pair
    (pressure_of_stress_germ st ha) (pressure_of_stress_germ (st.mono (fun _ e => congrArg Matrix.adjugate e)) hb)
  let h : BasedFrame d := ⟨c,inc,p.axes,by
    filter_upwards [c.openTarget.mem_nhds base] with z hz
    exact ⟨(fr z hz).1,(fr z hz).2.1,(str z hz).trans (fr z hz).2.2,fun i j => (p.axes_analytic i j z (sub hz)).contDiffAt⟩⟩
  exact ⟨h,mark,src,sub,inv,rfl,an⟩

end
end Ericksen.Plane
