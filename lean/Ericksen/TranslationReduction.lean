import Ericksen.TranslationShear
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local Phase Cartesian Matrix
open scoped ContDiff

private theorem shearSmooth (c : Chart) {x : V} (hx : x∈c.source) (u v : V) :
    ContDiffAt ℝ ∞ (translationShear (placed c) u v) x := by
  exact ((axisForm v).contDiff.contDiffAt.comp x (c.smooth.contDiffAt (c.openSource.mem_nhds hx))).sub
    (contDiffAt_const.mul (axisForm u).contDiff.contDiffAt)

theorem TranslationChartAt.affine_shear_of_constant_tilt {d T U u v y} (a : TranslationChartAt d T U u v y)
    (K : ℝ) (tilt : let ψ := translationShear (placed a.frame.chart) u v
                     ∀ᶠ x in 𝓝 a.frame.chart.base.coords, (∑ i,partialD i ψ x * partialD i ψ x)=K) :
    ∃ L : V →L[ℝ] ℝ, ∃ b : ℝ, translationShear (placed a.frame.chart) u v =ᶠ[𝓝 a.frame.chart.base.coords] fun z => L z+b := by
  obtain ⟨P,_,poisson,_⟩ := a.shear_poisson
  apply affine_of_constant_poisson_gradient _ _ P K _ poisson tilt
  filter_upwards [a.frame.chart.openSource.mem_nhds a.frame.chart.hasBase] with z hz
  exact shearSmooth _ hz _ _

theorem physical_high_bracket_tangent (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d, ∀ g : ℕ → BasedFrame d,
    (∀ n, brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ), 0<ε →
    (∀ n, ‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)=
      t.field (Ericksen.Phase.placed (g n).chart x)) → ∃ q : AnalyticTranslationTangent box g s t, ∀ y∈box.domain,
      Nonempty (TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y) := by
  obtain ⟨box,h⟩ := analytic_high_bracket_tangent d iso pos inj
  refine ⟨box,?_⟩; intro g nz high s t ε B pe band law
  obtain ⟨q⟩ := h g nz high s t ε B pe band law
  exact ⟨q,fun _ hy => q.physical_chart pos inj nz hy⟩
end
end Ericksen.Frame
