import Ericksen.CoherentMeridianChart

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility OrbitPair

/-- The two material traces of a based frame equal those of its fixed spectrum near the mark. -/
theorem based_meridian_trace_pair {d : V} (f : BasedFrame d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,tracePair (pullMetric (placed f.chart) x)=tracePair (diagonal d) := by
  let c := f.chart
  have cf : ContinuousAt (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [cf.tendsto.eventually f.frame,c.openSource.mem_nhds c.hasBase] with x e hx
  have df : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have eq : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv x hx)
  have read : tracePair (pullMetric (placed c) x)=tracePair (spatialB c (placed c x)) := by
    change tracePair ((chartJac (placed c) x).transpose*chartJac (placed c) x)=
      tracePair (gradient c.place (inverseCoord c (placed c x))*(gradient c.place (inverseCoord c (placed c x))).transpose)
    rw [eq,chartJac_eq df]; exact gram_pair_swap _
  rw [read,e.2.2.1,BlockStress.pair_conj _ _ e.2.1]

/-- Nearby points of the very same physical chart carry based frames with
the same signed axes and deformation. Incompressibility is rebased using
the fixed traces and the actual local pressure germs. -/
theorem based_meridian_rebase {d : V} (f : BasedFrame d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∃ (hx : x∈f.chart.source) (g : BasedFrame d),
      g.chart=f.chart.rebase x hx ∧ g.axes=f.axes := by
  let c := f.chart
  have cf : ContinuousAt (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [rebase_incompressible c f.inc (based_meridian_trace_pair f),c.openSource.mem_nhds c.hasBase,
    cf.tendsto.eventually (eventually_eventually_nhds.mpr f.frame)] with x hi hx fr
  exact ⟨hx,⟨c.rebase x hx,hi hx,f.axes,fr⟩,rfl,rfl⟩

/-- An actual chart constructs a family agreeing on its Cartesian slice
near the chosen base. Only its germ near y is asserted. -/
theorem local_meridian_chart_family {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) :
    ∃ (g : P → BasedFrame d) (u : P → V),g y=f ∧
      MeridianChartAgreement f (fun q => (g q).state) u s t y ∧
      (∀ᶠ q in 𝓝 y,∃ hx : sourceMeridianSlice f s y q ∈ f.chart.source,
        (g q).chart=f.chart.rebase (sourceMeridianSlice f s y q) hx ∧ (g q).axes=f.axes) := by
  classical
  let X := sourceMeridianSlice f s y
  have base : X y=f.chart.base.coords := source_meridian_slice_mark f s y
  let good := fun (q : P) (b : BasedFrame d) => ∃ hx : X q ∈ f.chart.source,b.chart=f.chart.rebase (X q) hx ∧ b.axes=f.axes
  have available : ∀ᶠ q in 𝓝 y,∃ b, good q b := by
    have lim : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := base ▸ (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
    filter_upwards [lim.eventually (based_meridian_rebase f)] with q h
    obtain ⟨m,b,eq,ax⟩ := h
    exact ⟨b,m,eq,ax⟩
  have atBase : good y f := by
    unfold good; rw [base]; exact ⟨f.chart.hasBase,rfl,rfl⟩
  let g := fun q => if q=y then f else if h : ∃ b,good q b then h.choose else f
  have gy : g y=f := by simp [g]
  have matchChart : ∀ᶠ q in 𝓝 y,good q (g q) := by
    filter_upwards [available] with q h
    by_cases eq : q=y
    · subst q; rwa [gy]
    · simpa only [g,if_neg eq,dif_pos h] using h.choose_spec
  refine ⟨g,chartMeridianVelocity f t ∘ placedMeridianSlice f s y,gy,⟨?_,Filter.EventuallyEq.rfl⟩,matchChart⟩
  filter_upwards [matchChart] with q h
  obtain ⟨m,eq,ax⟩ := h
  change state17 (eigenFrame d (g q).axes) _ ((g q).chart.place (g q).chart.base).coords = _
  rw [ax,eq]; rfl

end
end Ericksen.Plane
