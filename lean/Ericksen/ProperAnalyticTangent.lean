import Ericksen.ProperTranslationBlowup
import Ericksen.MovingScrewTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
/-- Physical matched proper fields with nonzero limiting base velocities produce a nonaffine analytic translation tangent. Its nominal generators are the constant limiting translations; all finite matches use the actual proper fields. -/
theorem proper_analytic_tangent {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,
    ∀ (g : ℕ → BasedFrame d) (s t : Generator 1) (u v : V),u≠0 → v≠0 →
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    Tendsto (fun n=>s.field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u) →
    Tendsto (fun n=>t.field (g n).point) atTop (𝓝 v) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=t.field (placed (g n).chart x)) →
    ∃ q : AnalyticTranslationTangent box g (KillingData.generator (0,u)) (KillingData.generator (0,v)),q.u=u ∧ q.v=v := by
  obtain ⟨box,ext⟩:=uniform_ruler_germs d iso
  refine ⟨box,?_⟩
  intro g s t u v nu nv nz high su tv physical
  obtain ⟨b,mem,φ,mono,lim⟩:=(compact_basedData d iso).tendsto_subseq (fun n=>(g n).initial_mem pos inj (nz n))
  let T:=rayEndpoint box.flow b
  have ex (n) : Nonempty (AnalyticRulerExtension box (g (φ n))) := by
    let f:=g (φ n)
    obtain ⟨S,an,ag⟩:=ext f.readings (f.initial_mem pos inj (nz _)) (f.scaled_cartesian_germ pos inj (nz _))
    exact ⟨⟨S,an,ag⟩⟩
  let a:=fun n=>(ex n).some
  obtain ⟨z,pde,alljets⟩:=realized_ruler_limit box pos inj (g ∘ φ) (fun n=>nz _) a mem lim
  have tr:=proper_translation_blowup box pos inj (g ∘ φ) (fun n=>nz _) (high.comp mono.tendsto_atTop)
    a mem lim s t (su.comp mono.tendsto_atTop)
    (tv.comp mono.tendsto_atTop) (fun n=>physical _)
  have non:=nonaffine_ruler_limit box pos inj (g ∘ φ) (fun n=>nz _) a mem lim
  have jets:=based_jets_limit pos inj (g ∘ φ) (fun n=>nz _) lim
  have unif:=rayEndpoint_uniform_limit box.flow box.large (fun n=>box.contains _ ((g (φ n)).initial_mem pos inj (nz _))) (box.contains _ mem) lim
  have inside : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have near := Filter.mem_of_superset (isOpen_ball.mem_nhds inside) pde
  have zT : T 0=b := z
  have mt : T 0∈basedData d := zT.symm ▸ mem
  obtain ⟨S,an,ag⟩ := ext T mt near
  have atT : AnalyticOnNhd ℝ T box.domain := by
    have ana := analytic_radial_of_germ box mt near an ag
    rw [zT] at ana; exact ana
  refine ⟨⟨φ,mono,b,mem,u,v,nu,nv,lim,(by simpa [KillingData.generator_field,KillingData.field] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>u) atTop (𝓝 u))),(by simpa [KillingData.generator_field,KillingData.field] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>v) atTop (𝓝 v))),a,jets,unif,z,pde,atT,alljets,tr,?_⟩,rfl,rfl⟩
  intro x hx L c eq
  have aff : AnalyticOnNhd ℝ (fun z => L z+c) box.domain := fun z _ => (L.analyticAt z).add analyticAt_const
  have ca : AnalyticOnNhd ℝ (inverseProjection ∘ T) box.domain := fun w hw => (inverseProjection.analyticAt _).comp (atT w hw)
  have all := ca.eqOn_of_preconnected_of_eventuallyEq
    aff (convex_ball _ _).isPreconnected hx eq
  apply non.self_of_nhds L c
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds inside) all


end
end Ericksen.Plane.Dilation
