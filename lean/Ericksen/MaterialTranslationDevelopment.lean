import Ericksen.MatchedAngularAlternatives
import Ericksen.OrbitPushforward

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Compatibility Matrix

/-- The full material Gram has zero first derivative along the fixed Cartesian
vector on a neighborhood of the original source mark. -/
def materialMetricStationary (c : Chart) (a : V) : Prop :=
  ∀ᶠ x in 𝓝 c.base.coords, ∀ u v : V,
    fderiv ℝ (fun z => Tilt.derivativeMetric (placed c) z u v) x a = 0

/-- On a smooth chart a material Killing field for the pulled-back metric
develops into an actual Euclidean Killing generator near the marked point. -/
theorem develop_local_metric_killing (c : Chart) (K : V → V)
    (localLaw : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧
      Tilt.kills (Tilt.derivativeMetric (placed c)) K x) :
    ∃ h : Generator 0, ∀ᶠ x in 𝓝 c.base.coords,
      fderiv ℝ (placed c) x (K x)=h.field (placed c x) := by
  let f := placed c
  let l := inverseCoord c
  let o := c.base.coords
  let H := (fun z => fderiv ℝ f z (K z)) ∘ l
  have sf (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have sl (y) (hy : y∈c.target) : DifferentiableAt ℝ l y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have left (x) (hx : x∈c.source) : l (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have right (y) (hy : y∈c.target) : f (l y)=y := congrArg Current.coords (c.rightInv _ hy)
  have law (x) (hx : x∈c.source) : H ∘ f =ᶠ[𝓝 x] fun z => fderiv ℝ f z (K z) :=
    Filter.mem_of_superset (c.openSource.mem_nhds hx) fun z hz => by simp [H,Function.comp_def,left z hz]
  have back : Tendsto l (𝓝 (f o)) (𝓝 o) := by
    have h : Tendsto l (𝓝 (f o)) (𝓝 (l (f o))) := (sl _ (c.mapsTo _ c.hasBase)).continuousAt.tendsto
    simpa only [left o c.hasBase] using h
  have regs : ∀ᶠ y in 𝓝 (f o),DifferentiableAt ℝ H y ∧ rate (fderiv ℝ H y) 0 := by
    filter_upwards [back.eventually localLaw,c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)] with y hy mem
    have hx := c.inverseMapsTo y mem
    have onto : Function.Surjective (fderiv ℝ f (l y)) :=
      LinearMap.surjective_of_injective (f := (fderiv ℝ f (l y)).toLinearMap) (placed_derivative_injective _ hx)
    have dh : DifferentiableAt ℝ H y :=
      (((sf _ hx).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl |>.clm_apply hy.1).comp y (sl _ mem)
    have eq := right y mem
    exact ⟨dh,eq ▸ Tilt.pushforward_rate f K H (sf _ hx) onto hy.1 (eq.symm ▸ dh) (law _ hx) hy.2⟩
  obtain ⟨h,hh,_⟩ := Tilt.generator_of_differentiable_killing H (f o) regs
  exact ⟨h,(law o c.hasBase).symm.trans (((sf o c.hasBase).continuousAt.tendsto.eventually hh))⟩

/-- A constant material velocity with constant spatial pushforward preserves
the material Gram to first order along that velocity. -/
theorem material_stationary_of_translation (c : Chart) (a b : V)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x a=b) : materialMetricStationary c a := by
  filter_upwards [eventually_eventually_nhds.mpr push,c.openSource.mem_nhds c.hasBase] with x law hx
  intro u v
  have e := Tilt.development_lie_reading (placed c) (fun _ => a) (fun _ => b)
    ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide))
    (differentiableAt_const _) (differentiableAt_const _) (law.mono fun _ h => h.symm) u v
  simpa [along,Tilt.derivativeMetric,dot] using e.symm

/-- At simple positive physical spectrum stationarity of the material Gram
in a fixed direction is equivalent to constancy of its pushed velocity. -/
theorem material_stationary_iff_translation {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (a : V) :
    materialMetricStationary f.chart a ↔
      ∃ b : V, ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x a=b := by
  refine ⟨fun h => ?_,fun ⟨b,p⟩ => material_stationary_of_translation _ _ b p⟩
  obtain ⟨t,matchLaw⟩ := develop_local_metric_killing f.chart (fun _ => a) (h.mono fun x hx =>
    ⟨differentiableAt_const _,fun u v => by simpa [Tilt.derivativeMetric,along,dot] using hx u v⟩)
  let s := KillingData.generator (0,a)
  have pm : forwardMatch f s t := by
    simpa only [forwardMatch,s,KillingData.generator_field,KillingData.field,LinearMap.map_zero₂,zero_add] using matchLaw
  have spin := (matched_spin_zero_iff f pos inj s t pm).mp (killingData_spin (0,a))
  refine ⟨t.translation,matchLaw.mono fun x hx => hx.trans ?_⟩
  rw [←Generator.data_field,KillingData.field]
  simp [Generator.data,spin]

end
end Ericksen.Plane.CylinderModes
