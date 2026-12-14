import Ericksen.CylinderRulerOrientation
import Ericksen.ContinuedCircleData
import Ericksen.CompactMeridianCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- In a pure source rotation, both axial displacement and a change of the
signed ruler leave the orbit velocity on the slice proportional to radius. -/
theorem slice_pure_velocity {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P)
    (nr : y 0≠0) (spin : dot s.spin s.spin≠0) (pure : dot s.spin s.translation=0) :
    s.field (sourceMeridianSlice f s y q)=(q 0/y 0) • s.field f.chart.base.coords := by
  let Y := s.field f.chart.base.coords
  have perp : dot s.spin Y=0 := by
    change dotProduct s.spin (s.field f.chart.base.coords)=0
    simp [Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
  have square : s.rotation (s.rotation Y) = (-dot s.spin s.spin) • Y := by
    have triple : s.rotation (s.rotation Y) = dot s.spin Y • s.spin - dot s.spin s.spin • Y := by
      simp only [s.rotation_eq_cross]; funext i; fin_cases i <;> simp [crossProduct,dot,Fin.sum_univ_three] <;> ring
    rw [triple,perp,zero_smul,zero_sub,neg_smul]
  have inc (v : V) : s.field (f.chart.base.coords+v)=Y+s.rotation v := by simp [Y,Generator.field]; abel
  have fixed : s.rotation s.spin=0 := by rw [s.rotation_eq_cross,cross_self]
  dsimp only [sourceMeridianSlice]
  rw [inc,Fin.sum_univ_two]
  simp only [sourceMeridianDirection,if_pos rfl,ite_true,show (1:Fin 2)≠0 by decide,if_false,map_add,
    map_smul,fixed,smul_zero,add_zero,smul_smul]
  change Y+(_ : ℝ) • s.rotation (s.rotation Y)=(q 0/y 0) • Y
  rw [square,smul_smul,←one_smul ℝ Y] at ⊢
  simp only [smul_smul,mul_one,←add_smul]
  congr 1; field_simp [nr,spin]; ring

/-- Both physical slope readings are constant near the marked source and target
points for a matched motion. The two pressure germs come from incompressibility. -/
theorem slopes_on_rebase {d : V} (f : BasedFrame d) (s t : Generator 0) (push : forwardMatch f s t) :
    (forceSlope (placed f.chart) s =ᶠ[𝓝 f.chart.base.coords] fun _ =>
      forceSlope (placed f.chart) s f.chart.base.coords) ∧
    (forceSlope (inverseCoord f.chart) t =ᶠ[𝓝 f.point] fun _ =>
      forceSlope (inverseCoord f.chart) t f.point) := by
  let c := f.chart
  have cb := c.openSource.mem_nhds c.hasBase
  have ct := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  obtain ⟨a,_,pa,_⟩ := Spectrum.linear_pressures c f.inc
  obtain ⟨_,b,_,pb⟩ := metric_pressures_of_incompressible c f.inc
  have ds : ∀ᶠ z in 𝓝 c.base.coords, DifferentiableAt ℝ (placed c) z :=
    Filter.mem_of_superset cb fun _ hz => (c.smooth.contDiffAt (c.openSource.mem_nhds hz)).differentiableAt (by simp)
  have dt : ∀ᶠ z in 𝓝 f.point, DifferentiableAt ℝ (inverseCoord c) z :=
    Filter.mem_of_superset ct fun _ hz => (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp)
  exact ⟨forceSlope_germ s t _ ((c.smooth.contDiffAt cb).of_le (by decide)) (ds.and push)
    (material_metric_pressure c f.inc.1 a pa),
    forceSlope_germ t s _ ((c.smoothInverse.contDiffAt ct).of_le (by decide))
    (dt.and (inverse_push_germ c s t push)) pb⟩

/-- The physical normalized state at a marked frame in length unit r. -/
def normMark {d : V} (f : BasedFrame d) (t : Generator 0) (r : ℝ) : AugmentedIndex → ℝ :=
  Sum.elim (dilation r f.state) (fun i => chartMeridianVelocity f t f.point i/r)

/-- The actual radial and axial ambient fields in the 20 normalized coordinates. -/
def stateField (d : V) (G : ℝ) (i : Fin 2) :=
  polynomialVelocity (if i=0 then normalizedRadialPoly d G else normalizedAxialPoly d (Real.sqrt G))

/-- From one matched germ obtain a single local family whose two pushforward
identities hold at every nearby point, with the same pressure readings and placement. -/
theorem local_physical_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0)
    (push : forwardMatch f s t) :
    ∃ (g : P → BasedFrame d) (Ξ : P → AugmentedIndex → ℝ), g y=f ∧ Ξ y=normMark f t (y 0) ∧
      ∀ᶠ q in 𝓝 y, 0<q 0 ∧ (g q).chart.base.coords=sourceMeridianSlice f s y q ∧
        Ξ q=normMark (g q) t (q 0) ∧ forwardMatch (g q) s t ∧
        forceSlope (placed (g q).chart) s (g q).chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
        forceSlope (inverseCoord (g q).chart) t (g q).point=forceSlope (inverseCoord f.chart) t f.point ∧
        ContDiffAt ℝ 2 Ξ q ∧ ∀ i,fderiv ℝ Ξ q (meridianInputField i q)=stateField d (dot s.spin s.spin) i (Ξ q) := by
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  let H := placedMeridianSlice f s y
  have spin : dot s.spin s.spin≠0 := fun eq => ns (dotProduct_self_eq_zero.mp eq)
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) :=
    source_meridian_slice_mark f s y ▸ (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have tar : Tendsto H (𝓝 y) (𝓝 f.point) :=
    placed_meridian_slice_mark f s y ▸ (placed_meridian_slice_smooth f s y).continuousAt.tendsto
  have orient := orientation_of_rebases f g s y hy pos inj reb
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have ⟨sf,tf⟩ := slopes_on_rebase f s t push
  have here := agreement.2.self_of_nhds
  have val : u y=chartMeridianVelocity f t f.point := by simpa [Function.comp_apply,placed_meridian_slice_mark] using here
  refine ⟨g,Ξ,gy,?_,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  filter_upwards [positive,reb,orient,src.eventually (eventually_eventually_nhds.mpr push),
    src.eventually sf,tar.eventually tf,agreement.1.eventuallyEq_nhds,agreement.2.eventuallyEq_nhds] with q hq rb σ motion forward inverse st vel
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=H q := by unfold BasedFrame.point; rw [chart]; rfl
  have slice := recentered_slice f (g q) s y q hy.ne' hq.ne' spin mark σ
  have hs : placedMeridianSlice (g q) s q=H := by unfold placedMeridianSlice; rw [chart,slice]; rfl
  have stEq : chartMeridianState (g q)=chartMeridianState f := by simp [chartMeridianState,axes]
  have velEq : chartMeridianVelocity (g q) t=chartMeridianVelocity f t := by funext z; simp [chartMeridianVelocity,axes]
  have localAgree : MeridianChartAgreement (g q) (fun z => (g z).state) u s t q := by
    unfold MeridianChartAgreement; rw [hs,stEq,velEq]; exact ⟨st,vel⟩
  have pushQ : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact motion
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point,velEq]; exact vel.self_of_nhds
  have jets := chart_agreement_meridian_jets g u s t q hq pos inj localAgree pushQ
    (vq ▸ chart_velocity_material_value (g q) s t _ hq pos inj pushQ)
  refine ⟨hq,mark,?_,pushQ,?_,?_,jets⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  · rw [chart]; exact forward
  · rw [point,chart]; exact inverse

end
end Ericksen.Plane.CylinderModes
