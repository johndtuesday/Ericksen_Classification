import Ericksen.MaterialCollarSlopes
import Ericksen.IntrinsicBracketNorm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The spatial bracket norm and reciprocal pulled back on one material sheet. -/
def materialChartPair {d} (c : MaterialCircleBand) (f : BasedFrame d) (x : V) : ℝ × ℝ :=
  let H := inverseCoord f.chart
  let y := placed f.chart x
  (intrinsicBracketNorm d (inverseStrain H) y, properCartesianReciprocal H c.spatial c.material y)

/-- Reading a chart at any nearby representative with the same forward germ
identifies both observables, even where the relative time form vanishes. -/
theorem material_pair_at_overlap {d} (inj : Function.Injective d) (c : MaterialCircleBand)
    (f h : BasedFrame d) {x : V} (inF : x ∈ f.chart.source) (mark : h.chart.base.coords=x)
    (same : placed h.chart =ᶠ[𝓝 x] placed f.chart) :
    materialChartPair c f x = (‖brackets h.state‖,
      properCartesianReciprocal (inverseCoord h.chart) c.spatial c.material h.point) := by
  have inH : x ∈ h.chart.source := mark ▸ h.chart.hasBase
  have image : h.point = placed f.chart x := by change placed h.chart h.chart.base.coords = _; rw [mark,same.self_of_nhds]
  have inv := inverse_germ_from_forward_overlap h.chart f.chart inH inF same
  rw [←mark] at inv
  change inverseCoord h.chart =ᶠ[𝓝 h.point] inverseCoord f.chart at inv
  obtain ⟨_,br,_⟩ := actual_intrinsic_bracket inj h inv
  simp only [materialChartPair]
  rw [←image,br]
  simp only [properCartesianReciprocal,inv.self_of_nhds,inv.fderiv_eq]

/-- At its material mark the chart's bracket component is continuous. -/
theorem material_chart_bracket_continuous {d} (inj : Function.Injective d)
    (c : MaterialCircleBand) (f : BasedFrame d) :
    ContinuousAt (fun x=>(materialChartPair c f x).1) f.chart.base.coords :=
  (actual_intrinsic_bracket inj f Filter.EventuallyEq.rfl).2.2.comp (f := placed f.chart)
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt

/-- Read a material point using any local representative of the given forward
germ. Values at unrealized points are only a total-function convention. -/
def materialGermPair (d : V) (c : MaterialCircleBand) (F : V → V) (x : V) : ℝ × ℝ := by
  classical
  exact if q : ∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart =ᶠ[𝓝 x] F then
    materialChartPair c q.choose x else 0

/-- At a realized mark the germ reading is independent of the representative.
No global inverse or choice of signs for the principal frame is needed. -/
theorem material_germ_pair_eq {d} (inj : Function.Injective d) (c : MaterialCircleBand)
    {F : V → V} {x : V} (h : BasedFrame d) (mark : h.chart.base.coords=x)
    (germ : placed h.chart =ᶠ[𝓝 x] F) :
    materialGermPair d c F x=(‖brackets h.state‖,
      properCartesianReciprocal (inverseCoord h.chart) c.spatial c.material h.point) := by
  classical
  have q : ∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart =ᶠ[𝓝 x] F := ⟨h,mark,germ⟩
  rw [materialGermPair,dif_pos q]
  exact material_pair_at_overlap inj c _ h ((congrArg (fun z => z ∈ q.choose.chart.source) q.choose_spec.1).mp q.choose.chart.hasBase) mark
    (germ.trans q.choose_spec.2.symm)

/-- On any continuous parameter through realized points a single marked chart
computes the entire germ of the two scalar readings. -/
theorem material_germ_pair_along {d} (inj : Function.Injective d) (c : MaterialCircleBand)
    {F : V → V} {γ : ℝ → V} {t : ℝ} (ct : ContinuousAt γ t) (f : BasedFrame d)
    (mark : f.chart.base.coords=γ t) (germ : placed f.chart =ᶠ[𝓝 (γ t)] F)
    (realized : ∀ s,∃ h : BasedFrame d,h.chart.base.coords=γ s ∧ placed h.chart =ᶠ[𝓝 (γ s)] F) :
    (fun s=>materialGermPair d c F (γ s)) =ᶠ[𝓝 t] fun s=>materialChartPair c f (γ s) := by
  have mem : γ t ∈ f.chart.source := mark ▸ f.chart.hasBase
  filter_upwards [ct.tendsto.eventually (f.chart.openSource.mem_nhds mem),
    ct.tendsto.eventually (eventually_eventually_nhds.mpr germ)] with s inside same
  obtain ⟨h,b,ag⟩ := realized s
  change placed f.chart =ᶠ[𝓝 (γ s)] F at same
  exact (material_germ_pair_eq inj c h b ag).trans
    (material_pair_at_overlap inj c f h inside b (ag.trans same.symm)).symm

end
end Ericksen.Plane.Dilation
