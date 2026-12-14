import Ericksen.FiniteMaterialPressure

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- An analytic placement and a measured differentiable pressure have
an analytic material pressure, including its additive constant. -/
theorem analytic_pressure_from_reading {F : V→V} {P : V→ℝ} {x : V} (an : AnalyticAt ℝ F x)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ P y ∧
      ∀ v,fderiv ℝ P y v=∑ j,v j*materialPressureReading F y j) : AnalyticAt ℝ P x := by
  apply OneTwist.analytic_coordinate_primitive (a:=fun j y=>materialPressureReading F y j) _ law
  have der {f : V→ℝ} (j : Fin 3) (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (partialD j f) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector j)).analyticAt _).comp h.fderiv
  have ent (i : Fin 3) := ((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp an
  intro j; exact Finset.univ.analyticAt_sum fun i _=>(der j (ent i)).mul
    (Finset.univ.analyticAt_sum fun k _=>der k (der k (ent i)))

/-- Lemma B.18 with its stated external interior theorem. A C³ local
placement, unit determinant near the mark, and one actual neo-Hookean
pressure suffice. The placement, given inverse, and both pressures are
analytic. Neither a smooth chart nor separate pressure regularity is assumed. -/
theorem finite_neo_hookean_analytic (interior : mixedInteriorRegularity)
    (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac e y).det=1) {p : V→ℝ}
    (bal : pressureBalances (finiteSpatialStrain e) p (e x)) :
    AnalyticAt ℝ (e : V→V) x ∧ AnalyticAt ℝ (e.symm : V→V) (e x) ∧
      AnalyticAt ℝ (p ∘ e) x ∧ AnalyticAt ℝ p (e x) := by
  obtain ⟨sp,sys⟩ := finite_physical_mixed_data e hx sf vol bal
  have af := interior _ _ _ sf sp sys
  obtain ⟨i,eq⟩ := finite_derivative_equiv (sf.differentiableAt (by decide)) (vol.self_of_nhds ▸ one_ne_zero)
  have ai := e.analyticAt_symm' hx af eq
  have ap := analytic_pressure_from_reading af (finite_material_differential e hx sf vol bal)
  have back : AnalyticAt ℝ (p ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ ap
  refine ⟨af,ai,ap,(back.comp ai).congr ?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  simp only [Function.comp_apply,e.right_inv hy]

end
end Ericksen.Variable
