import Ericksen.InversePatchEquilibrium
import Ericksen.CircleThreshold

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

private theorem field_analytic (g : Generator 0) (x : V) : AnalyticAt ℝ g.field x := by
  have eq : g.field=fun z => g.rotation z+g.translation := by funext z; simp [Generator.field]
  rw [eq]; exact (g.rotation.analyticAt x).add analyticAt_const

/-- The original matched source and target generators still intertwine at every
point of the physical inverse ball. Only their forward germ is required at entry. -/
theorem InverseFramePatch.motion {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    (s t : Generator 0) (push : ∀ᶠ x in 𝓝 g.chart.base.coords,
      fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x)) :
    ∀ y∈ball g.point r,fderiv ℝ p.inverse y (t.field y)=s.field (p.inverse y) := by
  have a : AnalyticOnNhd ℝ (fun z => fderiv ℝ p.inverse z (t.field z)) (ball g.point r) := by
    intro x hx
    let ev := (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V)
    exact (ev.analyticAt_bilinear _).comp ((field_analytic t x).prod (p.analytic x hx).fderiv)
  have b : AnalyticOnNhd ℝ (fun z => s.field (p.inverse z)) (ball g.point r) :=
    fun _ hx => (field_analytic s _).comp (p.analytic _ hx)
  have eq : (fun z => fderiv ℝ p.inverse z (t.field z)) =ᶠ[𝓝 g.point] (fun z => s.field (p.inverse z)) := by
    filter_upwards [p.agrees,p.agrees.fderiv (𝕜 := ℝ),inverse_push_germ g.chart s t push] with y e h q
    rw [e,h]; exact q
  exact fun _ hy => a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected (mem_ball_self pr) eq hy

/-- On a genuine chart the inverse differential law on its target implies the
forward differential law throughout its source. -/
theorem forward_motion_of_inverse (c : Chart) (s t : Generator 0)
    (push : ∀ y∈c.target, fderiv ℝ (inverseCoord c) y (t.field y)=s.field (inverseCoord c y)) :
    ∀ x∈c.source, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x) := by
  intro x hx
  let y := placed c x
  let ψ := inverseCoord c
  have hy := c.mapsTo _ hx
  have ix : ψ y=x := congrArg Material.coords (c.leftInv _ hx)
  have eq : placed c ∘ ψ =ᶠ[𝓝 y] id := Filter.mem_of_superset (c.openTarget.mem_nhds hy)
    (fun z hz => congrArg Current.coords (c.rightInv _ hz))
  have der := eq.fderiv_eq (𝕜 := ℝ)
  have reg : DifferentiableAt ℝ (placed c) (ψ y) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ hy))).differentiableAt (by simp)
  have dr : DifferentiableAt ℝ ψ y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  rw [fderiv_comp _ reg dr,fderiv_id] at der
  have tr := push y hy
  change fderiv ℝ ψ y (t.field y)=s.field (ψ y) at tr
  rw [ix] at tr der
  rw [←tr]; exact DFunLike.congr_fun der _

/-- At the old mark and nearby material points the forward Gram energy is fixed by
the ordered spectrum. -/
theorem forward_gram_energy {d} (g : BasedFrame d) :
    gramEnergy (placed g.chart) =ᶠ[𝓝 g.chart.base.coords] fun _ => tr (diagonal d)/2 := by
  let c := g.chart
  have cb := c.openSource.mem_nhds c.hasBase
  have ct : ContinuousAt (placed c) c.base.coords := (c.smooth.contDiffAt cb).continuousAt
  filter_upwards [cb,ct.tendsto.eventually g.frame] with x hx sp
  have ib : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  have dt : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have e : tr (spatialB c (placed c x))=tr (diagonal d) := by
    rw [sp.2.2.1]; exact congrFun (BlockStress.pair_conj _ _ sp.2.1) 0
  change tr (gradient c.place (inverseCoord c (placed c x)) * (gradient c.place (inverseCoord c (placed c x))).transpose)=_ at e
  rw [ib] at e
  change gramEnergy (placed c) x=tr (diagonal d)/2
  unfold gramEnergy; rw [chartJac_eq dt,←e]
  congr 1; exact Finset.sum_comm

/-- At fixed spectrum the material longitudinal force equals the physical spatial
strain-divergence reading of the matched target generator on a whole marked germ. -/
theorem forward_slope_in_target {d} (g : BasedFrame d) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x)) :
    (fun y => dot (divergence (spatialB g.chart) y) (t.field y)) =ᶠ[𝓝 g.point]
      fun _ => forceSlope (placed g.chart) s g.chart.base.coords := by
  let c := g.chart
  let f := placed c
  let ψ := inverseCoord c
  obtain ⟨p,_,hp,_⟩ := Spectrum.linear_pressures c g.inc
  have hm := material_metric_pressure c g.inc.1 p hp
  have cb := c.openSource.mem_nhds c.hasBase
  have ct : ContinuousAt f c.base.coords := (c.smooth.contDiffAt cb).continuousAt
  have df : ∀ᶠ x in 𝓝 c.base.coords, DifferentiableAt ℝ f x := Filter.mem_of_superset cb
    (fun z hz => (c.smooth.contDiffAt (c.openSource.mem_nhds hz)).differentiableAt (by simp))
  have flat := forceSlope_germ s t f (c.smooth.contDiffAt cb |>.of_le (by decide)) (df.and push) hm
  have near : ∀ᶠ x in 𝓝 c.base.coords, dot (divergence (spatialB c) (f x)) (t.field (f x))=forceSlope f s c.base.coords := by
    filter_upwards [df,push,flat,ct.tendsto.eventually (pressure_reads_force hp),pressure_reads_force hm,
      eventually_eventually_nhds.mpr (forward_gram_energy g)] with x dx motion const dp dm energy
    change gramEnergy f =ᶠ[𝓝 x] (fun _ => tr (diagonal d)/2) at energy
    have smoothE : DifferentiableAt ℝ (gramEnergy f) x := (differentiableAt_const _).congr_of_eventuallyEq energy
    have de : fderiv ℝ (gramEnergy f) x=0 := by rw [energy.fderiv_eq,fderiv_const]; rfl
    have dd : DifferentiableAt ℝ (fun z => p (f z)) x := dp.1.comp x dx
    have act := dm.2 (s.field x)
    change fderiv ℝ (fun z => p (f z)+gramEnergy f z) x (s.field x)=forceSlope f s x at act
    rw [fderiv_add dd smoothE,de,add_zero] at act
    change fderiv ℝ (p ∘ f) x (s.field x)=_ at act
    rw [fderiv_comp _ dp.1 dx,ContinuousLinearMap.comp_apply,motion,dp.2] at act
    exact act.trans const
  have target := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have ix : ψ g.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have back : Tendsto ψ (𝓝 g.point) (𝓝 c.base.coords) := ix ▸ (c.smoothInverse.contDiffAt target).continuousAt.tendsto
  filter_upwards [target,back.eventually near] with y hy he
  have iy : f (ψ y)=y := congrArg Current.coords (c.rightInv _ hy)
  rwa [iy] at he

end
end Ericksen.Plane
