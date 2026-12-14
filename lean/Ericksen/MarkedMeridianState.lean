import Ericksen.AxialFixedGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The twenty normalized entries read on the meridian of the specified
deformation, with its actual placement and its fixed signed principal frame. -/
def markedMeridianState {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) : P → AugmentedIndex → ℝ :=
  realAugmentedPoint ∘ rotationReading (chartMeridianState f ∘ placedMeridianSlice f s y)
    (chartMeridianVelocity f t ∘ placedMeridianSlice f s y)

theorem marked_meridian_value {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) :
    markedMeridianState f s t y y=normMark f t (y 0) := by
  simp only [markedMeridianState,Function.comp_apply,rotationReading,placed_meridian_slice_mark]
  rfl

/-- The physical pushforward equations at the specified mark hold for its
canonical reading. Germ agreement transfers both derivatives from the existing
local construction. -/
theorem marked_meridian_push {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    let X := markedMeridianState f s t y
    ContDiffAt ℝ 2 X y ∧ ∀ i,fderiv ℝ X y (meridianInputField i y)=stateField d (dot s.spin s.spin) i (X y) := by
  obtain ⟨g,u,_,agree,sm,fields⟩ := local_physical_meridian_pushforwards f s t y hy pos inj push
  let X := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  have eq : X =ᶠ[𝓝 y] markedMeridianState f s t y := by
    filter_upwards [agree.1,agree.2] with q st vel
    dsimp [X,markedMeridianState,rotationReading,Function.comp_def] at *
    rw [st,vel]
  refine ⟨sm.congr_of_eventuallyEq eq.symm,?_⟩
  intro i
  rw [←eq.fderiv_eq,←eq.self_of_nhds]
  exact fields i

/-- Recentring on the same signed slice preserves the complete canonical reading. -/
theorem marked_meridian_rebase {d : V} (f g : BasedFrame d) (s t : Generator 0) {y q : P}
    (hy : y 0≠0) (hq : q 0≠0) (spin : dot s.spin s.spin≠0)
    {hx : sourceMeridianSlice f s y q∈f.chart.source}
    (chart : g.chart=f.chart.rebase (sourceMeridianSlice f s y q) hx) (axes : g.axes=f.axes)
    (orient : signedRulerVolume (radiusRulers g (q 0) 0).2.2.1=signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) :
    markedMeridianState g s t q=markedMeridianState f s t y := by
  have mark : g.chart.base.coords=sourceMeridianSlice f s y q := by rw [chart]; rfl
  have slice := recentered_slice f g s y q hy hq spin mark orient
  have eq : placedMeridianSlice g s q=placedMeridianSlice f s y := by unfold placedMeridianSlice; rw [chart,slice]; rfl
  have vel : chartMeridianVelocity g t=chartMeridianVelocity f t := by funext z; simp [chartMeridianVelocity,axes]
  simp [markedMeridianState,eq,chartMeridianState,vel,axes]

/-- A single canonical state map satisfies both normalized equations on an open
neighborhood in the physical meridian. -/
theorem marked_meridian_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t) :
    let X := markedMeridianState f s t y
    ∀ᶠ q in 𝓝 y,ContDiffAt ℝ 2 X q ∧
      ∀ i,fderiv ℝ X q (meridianInputField i q)=stateField d (dot s.spin s.spin) i (X q) := by
  obtain ⟨g,_,_,_,reb⟩ := local_meridian_chart_family f s t y
  have ct : Tendsto (sourceMeridianSlice f s y) (𝓝 y) (𝓝 f.chart.base.coords) :=
    source_meridian_slice_mark f s y ▸ (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  filter_upwards [pr,reb,orientation_of_rebases f g s y hy pos inj reb,
    ct.eventually (eventually_eventually_nhds.mpr push)] with q hq data orient motion
  obtain ⟨_,chart,axes⟩ := data
  have ns : dot s.spin s.spin≠0 := fun h => spin (dotProduct_self_eq_zero.mp h)
  rw [←marked_meridian_rebase f (g q) s t hy.ne' hq.ne' ns chart axes orient]
  apply marked_meridian_push _ _ _ _ hq pos inj
  unfold forwardMatch
  rw [chart]
  exact motion

theorem marked_axial_independence {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (fixed : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0) :
    axialIndependentAt (markedMeridianState f s t y) y := by
  have patch := marked_meridian_patch f s t y hy pos inj spin push
  obtain ⟨ε,hε,rect⟩ := axial_fixed_rectangle _ _ hy (fun i => (physical_field_contDiff d _ i).contDiffAt)
    ((marked_meridian_value f s t y).symm ▸ fixed) (patch.mono fun _ h => ⟨h.1.differentiableAt (by norm_num),h.2⟩)
  exact box_axial_independence hε rect

end
end Ericksen.Plane.CylinderModes
