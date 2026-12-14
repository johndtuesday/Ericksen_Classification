import Ericksen.PhysicalRankTwoAffinity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At the target point of every sufficiently nearby material affine germ,
all three simple-spectrum principal twists vanish in the supplied frame. -/
theorem material_affinity_zero_twists {d : V} (f : BasedFrame d) (inj : Function.Injective d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ hx : x∈f.chart.source,affinePositive (f.chart.rebase x hx) →
      ∀ i,principalTwist f.axes i (placed f.chart x)=0 := by
  have spec : spectralGerm d (spatialB f.chart) f.axes f.point:=f.frame.mono fun _ h=>h.2
  have cf : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point):=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  filter_upwards [cf.eventually (eventually_eventually_nhds.mpr spec)] with x sx
  intro hx af
  obtain ⟨M,flat⟩:=affine_spatial_strain_constant _ af
  exact constant_strain_zero_twists inj sx flat

/-- One nonzero measured principal twist at the spatial mark rules out
rank two throughout a material neighborhood of a matched pure-dilation
germ. In every aligned ruler the transverse speed derivative vanishes. -/
theorem twisting_dilations_transverse_zero {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x))
    (tw : ∃ i,principalTwist f.axes i f.point≠0) :
    ∃ p q,D.field p=0 ∧ J.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart);let G:=sphereGram T p r E
        0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)=0 := by
  obtain ⟨p,q,dp,jq,aff⟩:=matched_rank_two_affine f pos inj nk D J sd sj push
  obtain ⟨i,ni⟩:=tw
  have nz:=(principalTwist_continuousAt f.frame.self_of_nhds.2.2.2 i).eventually_ne ni
  have cf : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point):=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  refine ⟨p,q,dp,jq,?_⟩
  filter_upwards [aff,material_affinity_zero_twists f inj,cf.eventually nz,f.chart.openSource.mem_nhds f.chart.hasBase] with x h z n hx
  intro r hr E ort pt
  dsimp only
  intro grad align
  by_contra b
  exact n (z hx (h hx r hr E ort pt grad align b) i)

end
end Ericksen.Plane.Dilation
