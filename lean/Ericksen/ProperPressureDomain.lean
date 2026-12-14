import Ericksen.ProperPhysicalRow
import Ericksen.FinitePhysicalPatches

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Physical matching, Cartesian pressure slope, and trace at one point.
The three readings make sense even at a stationary orbit. -/
def properPressureData (F : V → V) (Y D : Generator 1) (k L : ℝ) (z : V) : Prop :=
  fderiv ℝ F z (Y.field z)=D.field (F z) ∧ dot (divergence (pullMetric F) z) (Y.field z)=k ∧ (pullMetric F z).trace=L

/-- A measured pressure slope and the fixed pair of traces give forward and
inverse physical data near their original marked points. -/
theorem proper_marked_pressure_data {d} (f : BasedFrame d) (Y D : Generator 1) (kp km : ℝ)
    (matchG : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (forward : dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp)
    (inverse : dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    (∀ᶠ x in 𝓝 f.chart.base.coords,properPressureData (placed f.chart) Y D kp (diagonal d).trace x) ∧
      ∀ᶠ x in 𝓝 f.point,properPressureData (inverseCoord f.chart) D Y km (diagonal d).adjugate.trace x := by
  obtain ⟨P,S,b,c,h,j⟩:=paired_proper_pressure_constants f.chart f.inc Y D matchG
  have source:=pressure_reads_force b
  have target:=pressure_reads_force c
  constructor
  · filter_upwards [matchG,source,h,based_material_trace_pair f] with x mx fx sx tx
    exact ⟨mx,(fx.2 _).symm.trans (sx.trans ((source.self_of_nhds.2 _).trans forward)),congrArg (fun t : Pair=>t 0) tx⟩
  · filter_upwards [inverse_proper_match f.chart Y D matchG,target,j,inverse_fixed_trace f] with x mx fx sx tx
    exact ⟨mx,(fx.2 _).symm.trans (sx.trans ((target.self_of_nhds.2 _).trans inverse)),tx⟩

/-- Germ agreement of placements preserves all three readings, including
the divergence which differentiates the metric a second time. -/
theorem proper_data_congr {F G : V → V} {p : V} (eq : F =ᶠ[𝓝 p] G) (Y D : Generator 1) (k L : ℝ) :
    properPressureData F Y D k L p ↔ properPressureData G Y D k L p := by
  have gram : pullMetric F =ᶠ[𝓝 p] pullMetric G:=by
    filter_upwards [eventually_eventually_nhds.mpr eq] with z ez
    change F =ᶠ[𝓝 z] G at ez
    have j : chartJac F z=chartJac G z:=by
      ext i j
      have e : (fun w=>F w i) =ᶠ[𝓝 z] fun w=>G w i:=ez.mono fun w h=>congrFun h i
      exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _
    simp only [pullMetric,j]
  unfold properPressureData
  rw [eq.fderiv_eq,eq.self_of_nhds,divergence_of_germ gram,gram.self_of_nhds]

private theorem field_analytic (Y : Generator 1) (x : V) : AnalyticAt ℝ Y.field x := by
  change AnalyticAt ℝ (fun z : V=>(1:ℝ) • z+Y.rotation z+Y.translation) x
  exact (((analyticAt_const (v:=(1:ℝ))).smul analyticAt_id).add (Y.rotation.analyticAt x)).add analyticAt_const

/-- Analytic uniqueness carries the original matching, slope and trace
throughout the whole connected analytic continuation. No common bound on
the radii of the initial pressure germs is required. -/
theorem proper_data_on_domain {U : Set V} (conn : IsPreconnected U) {p : V} (hp : p∈U)
    (F : V → V) (an : AnalyticOnNhd ℝ F U) (Y D : Generator 1) (k L : ℝ)
    (germ : ∀ᶠ z in 𝓝 p,properPressureData F Y D k L z) :
    ∀ z∈U,properPressureData F Y D k L z := by
  have a : AnalyticOnNhd ℝ (fun z=>fderiv ℝ F z (Y.field z)) U:=by
    intro x hx
    let ev := (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V)
    exact (ev.analyticAt_bilinear _).comp ((field_analytic Y x).prod (an x hx).fderiv)
  have b : AnalyticOnNhd ℝ (fun z=>D.field (F z)) U:=fun x hx=>(field_analytic _ _).comp (an x hx)
  have force : AnalyticOnNhd ℝ (fun z=>dot (divergence (pullMetric F) z) (Y.field z)) U:=by
    intro x hx
    exact Finset.univ.analyticAt_sum fun i _=>(analytic_metric_force (an x hx) i).mul
      (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).analyticAt _).comp (field_analytic Y x))
  have tr : AnalyticOnNhd ℝ (fun z=>(pullMetric F z).trace) U:=by
    intro x hx
    have J (i j : Fin 3) : AnalyticAt ℝ (fun z=>chartJac F z i j) x:=by
      have comp:=((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).analyticAt _).comp (an x hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVector j : V)).analyticAt _).comp comp.fderiv
    exact Finset.univ.analyticAt_sum fun i _=>Finset.univ.analyticAt_sum fun j _=>(J j i).mul (J j i)
  intro z hz
  exact ⟨a.eqOn_of_preconnected_of_eventuallyEq b conn hp (germ.mono fun _ h=>h.1) hz,
    force.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hp (germ.mono fun _ h=>h.2.1) hz,
    tr.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hp (germ.mono fun _ h=>h.2.2) hz⟩

/-- Transfer marked physical data to a connected analytic realization of the
same placement germ, including its separately prescribed force slope. -/
theorem proper_data_on_agreeing_domain {F G : V → V} {U : Set V} (conn : IsPreconnected U)
    {p : V} (hp : p∈U) (an : AnalyticOnNhd ℝ F U) (eq : F =ᶠ[𝓝 p] G) (Y D : Generator 1) (k L : ℝ)
    (germ : ∀ᶠ z in 𝓝 p,properPressureData G Y D k L z) :
    ∀ z∈U,properPressureData F Y D k L z := by
  apply proper_data_on_domain conn hp _ an
  filter_upwards [eventually_eventually_nhds.mpr eq,germ] with z ez hz
  exact (proper_data_congr ez Y D k L).mpr hz

end
end Ericksen.Plane.Dilation
