import Ericksen.ProperAnalyticZoom

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
/-- On a common realized ball a high-bracket limit intertwines translations.
The finite germs satisfy the matched unit-rate proper equations. Their scalar and skew derivatives both carry the vanishing bracket scale. -/
theorem proper_translation_blowup {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) (s t : Generator 1) {u v : V}
    (su : Tendsto (fun n => s.field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u))
    (tv : Tendsto (fun n => t.field (g n).point) atTop (𝓝 v))
    (matchG : ∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)=
      t.field (Ericksen.Phase.placed (g n).chart x)) :
    ∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ rayEndpoint box.flow b) x v=u := by
  let S := rayEndpoint box.flow b
  obtain ⟨_,laws,cvg⟩ := realized_ruler_limit box pos inj g nz a hb lim
  have small : Tendsto (fun n => (g n).scale) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp high
  intro x hx
  have lx : Tendsto (fun n => (a n).map x) atTop (𝓝 (S x)) := (cvg []).tendsto_at hx
  have vi : Tendsto (fun n => t.field (g n).point+(g n).scale • properIncrement t x) atTop (𝓝 v) := by
    simpa using tv.add (small.smul (tendsto_const_nhds (x := properIncrement t x)))
  have sc := su.add (small.smul ((((properIncrement s).continuous.comp inverseProjection.continuous).continuousAt.tendsto).comp lx))
  have rhs : Tendsto (fun n => s.field (inverseCoord (g n).chart (g n).point)+(g n).scale • properIncrement s (inverseProjection ((a n).map x)))
      atTop (𝓝 u) := by simpa using sc
  have lc : Continuous (fun z : RulerData × V => inverseDifferential d z.1 z.2) := by
    have eq (z : RulerData × V) : inverseDifferential d z.1 z.2=
        ∑ i, z.2 i • inverseDifferential d z.1 (basisVector i) := by
      have h : z.2=∑ i, z.2 i • basisVector i := by ext j; simp [basisVector]
      conv_lhs => rw [h,map_sum]; simp only [map_smul]
    simp_rw [eq]; apply continuous_finset_sum; intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_iff_continuousAt.mpr
      (fun y => (inverseDifferential_analytic d (basisVector i) y trivial).continuousAt)).comp continuous_fst)
  have lhs := lc.continuousAt.tendsto.comp (lx.prodMk_nhds vi)
  have unique := tendsto_nhds_unique lhs (rhs.congr (fun n => (proper_zoom_on (a n) pos inj (nz n) s t (matchG n) x hx).symm))
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw (laws x hx))).fderiv]; exact unique


end
end Ericksen.Plane.Dilation
