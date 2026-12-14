import Ericksen.ProjectiveOrbitBox
import Ericksen.StateRankNeighborhood

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Meridian Cartesian Compatibility KillingFlow
open scoped ContDiff

/-- Exact physical data of the rank-two case: two matched pure rotations,
an off-axis material mark, a nonzero pressure slope in either body and at
least one nonzero spatial principal twist at the marked physical state. -/
structure TwistingPurePair {d : V} (f : BasedFrame d) where
  source : Generator 0
  target : Generator 0
  source_spin : source.spin≠0
  target_spin : target.spin≠0
  source_pure : dot source.spin source.translation=0
  target_pure : dot target.spin target.translation=0
  off_axis : source.field f.chart.base.coords≠0
  matched : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (source.field x)=target.field (placed f.chart x)
  slope : forceSlope (placed f.chart) source f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) target f.point≠0
  twist : ∃ i,principalTwist f.axes i f.point≠0

/-- The matched target orbit is nonstationary at the mark of a pure pair. -/
theorem twisting_target_moves {d : V} {f : BasedFrame d} (h : TwistingPurePair f) : h.target.field f.point≠0 := by
  intro bad
  have eq := h.matched.self_of_nhds
  change _=h.target.field f.point at eq
  rw [bad] at eq
  exact h.off_axis (placed_derivative_injective f.chart f.chart.hasBase (eq.trans (map_zero _).symm))

/-- Euler transversality supplies an available weighted-projective chart
at the given mark, without selecting a nonzero coordinate as extra data. -/
theorem twisting_projective_pivot {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) : ∃ j,f.state j≠0 := by
  obtain ⟨off,_,_,_⟩ := twisting_pure_pair_state_ranks f pos inj h.source h.target h.source_spin h.target_spin
    h.source_pure h.target_pure h.off_axis h.matched h.slope h.twist
  by_contra! zero
  exact off (show euler f.state∈_ by
    rw [show euler f.state=0 by ext i; simp [euler,zero]]
    exact Submodule.zero_mem _)

/-- Smoothness of the normalized physical state near a nonzero pivot. -/
theorem physical_projective_smooth {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {j : Fin 17} (nz : f.state j≠0) : ContDiffAt ℝ ∞ (projectiveSlice j ∘ chartMeridianState f) f.point := by
  obtain ⟨_,mark,_,_,h⟩ := f.system pos inj
  have sm : ContDiffAt ℝ ∞ (chartMeridianState f) f.point := h.state_smooth mark
  exact (projective_slice_smooth j (chartMeridianState f f.point) nz).comp f.point sm

/-- Rebase the matched rotations on the original chart. Throughout a target
neighborhood the actual normalized state derivative kills the target velocity. -/
theorem physical_projective_orbit_null {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    {j : Fin 17} (nz : f.state j≠0) :
    let F := projectiveSlice j ∘ chartMeridianState f
    ∀ᶠ z in 𝓝 f.point,DifferentiableAt ℝ F z ∧ fderiv ℝ F z (t.field z)=0 := by
  intro F
  let c := f.chart
  have mem := c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←base]; exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  obtain ⟨U,mark,_,_,sys⟩ := f.system pos inj
  have pivot : ∀ᶠ z in 𝓝 f.point,chartMeridianState f z j≠0 :=
    ((contDiffAt_pi.mp (sys.state_smooth mark) j).continuousAt).eventually_ne nz
  filter_upwards [lim.eventually (based_meridian_rebase f),lim.eventually (eventually_eventually_nhds.mpr push),
    c.openTarget.mem_nhds mem,sys.op.mem_nhds mark,pivot] with z available ps inside hz nj
  obtain ⟨_,g,eq,axes⟩ := available
  have p : g.point=z := by rw [BasedFrame.point,eq]; exact congrArg Current.coords (c.rightInv _ inside)
  have gp : ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x) := by
    rw [eq]; exact ps
  have state : chartMeridianState g=chartMeridianState f := by simp only [chartMeridianState,axes]
  have kill := matched_chart_state_derivative g s t pos inj gp
  rw [state,p] at kill
  have ds : DifferentiableAt ℝ (chartMeridianState f) z := (sys.state_smooth hz).differentiableAt (by simp)
  have dp := (projective_slice_smooth j _ nj).differentiableAt (by simp)
  refine ⟨dp.comp z ds,?_⟩
  change fderiv ℝ (projectiveSlice j ∘ chartMeridianState f) z _=0
  rw [fderiv_comp z dp ds,ContinuousLinearMap.comp_apply,kill,map_zero]

/-- In any available slice the physical normalized state has constant
rank two near the original mark and its exact null line is the actual rotation. -/
theorem twisting_projective_rank_neighborhood {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) {j : Fin 17} (nz : f.state j≠0) :
    let F := projectiveSlice j ∘ chartMeridianState f
    ∀ᶠ z in 𝓝 f.point,Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap)=2 ∧
      LinearMap.ker (fderiv ℝ F z).toLinearMap=Submodule.span ℝ {h.target.field z} := by
  intro F
  have rk := twisting_projective_rank_at_mark f pos inj h.source h.target h.source_spin h.target_spin h.source_pure h.target_pure h.off_axis h.matched h.slope h.twist j nz
  have moving : ∀ᶠ z in 𝓝 f.point,h.target.field z≠0 :=
    (show Continuous h.target.field from by unfold Generator.field; fun_prop).continuousAt.eventually_ne (twisting_target_moves h)
  exact state_rank_two_kernel_near F _ _ (physical_projective_smooth pos inj nz) rk <|
    moving.and ((physical_projective_orbit_null f pos inj _ _ h.matched nz).mono fun _ hz => hz.2)

/-- The complete image germ is a smooth real two-dimensional graph of
linear readings, with the matched target Killing flow as its orbit coordinate. -/
theorem twisting_physical_orbit_box {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) {j : Fin 17} (nz : f.state j≠0) :
    Nonempty (StateOrbitBox (projectiveSlice j ∘ chartMeridianState f) h.target f.point) := by
  exact real_state_orbit_box _ _ _ (twisting_target_moves h) (physical_projective_smooth pos inj nz)
    (twisting_projective_rank_neighborhood f pos inj h nz).self_of_nhds.1
    (state_killing_flow_invariance _ _ _ (physical_projective_orbit_null f pos inj _ _ h.matched nz))

end
end Ericksen.Plane
