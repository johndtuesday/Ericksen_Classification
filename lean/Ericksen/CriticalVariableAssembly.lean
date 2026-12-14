import Ericksen.ClassicalBallReturn
import Ericksen.NeoHookeanAnalyticReturn
import Ericksen.ConstantSpectrum

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- For a universally equilibrated physical chart, the specialized Morrey
interior implication supplies an entire material ball of analytic placement
and unit Jacobian. No analytic germ or pressure is supplied by the caller. -/
theorem universal_analytic_material_ball {c:Chart} (inc:incompressible c) (interior:mixedInteriorRegularity) :
    ∃ r:ℝ,0<r ∧ Metric.ball c.base.coords r⊆c.source ∧ AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r) ∧
      ∀ x∈Metric.ball c.base.coords r,jacobian c ⟨x⟩=1 := by
  obtain ⟨p,_,hp,_⟩:=Ericksen.Local.Spectrum.linear_pressures c inc
  have an:=(physical_analytic_return interior c p inc.1 hp).1
  obtain ⟨N,op,mem,sub,vol⟩:=inc.1
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp (Filter.Eventually.and (show ∀ᶠ y in 𝓝 c.base.coords,y∈N from op.mem_nhds mem) an.eventually_analyticAt)
  exact ⟨r,pr,fun x hx=>sub (ball hx).1,fun x hx=>(ball hx).2,fun x hx=>vol _ (ball hx).1⟩

/-- The conditional B.19 assembly on the original physical germ. It needs
the mixed-system interior theorem and access to a regular physical spectral
patch arbitrarily close to the mark. Analyticity, the classical seed, and
continuation through the exceptional mark are all conclusions. -/
theorem critical_variable_return {c:Chart} (inc:incompressible c) (interior:mixedInteriorRegularity)
    (patches:∀ r:ℝ,0<r → ∃ (x:V) (hx:x∈c.source),x∈Metric.ball c.base.coords r ∧
      regularVariableSpectralPatch (c.rebase x hx)) :
    ∃ f:Family,regularVariableFamily f ∧ listedFamily c f := by
  obtain ⟨r,pr,sub,an,vol⟩:=universal_analytic_material_ball inc interior
  obtain ⟨x,_,mem,patch⟩:=patches r pr
  exact variable_subpatch_based_classification pr sub an vol mem patch
end
end Ericksen.Variable
