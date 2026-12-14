import Ericksen.TangentChartFields
import Ericksen.VerifiedMixedCylinderModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- The fixed-data actual locus lies locally in a regular analytic manifold
through a stationary mixed block whose tangent dimension is at most five. -/
theorem physical_mixed_chart {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    let S := actualLocus d G H k l
    ∃ C : IdealTangentChart S o, Module.finrank ℝ (idealTangent S o)≤5 ∧
      ∀ᶠ x in 𝓝[S] o,∃ v : idealTangent S o, v.val∈C.chart.target ∧ chartParam C v=x := by
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  exact ⟨C,mixed_tangent_dimension pos inj mem block mix rf zf,chart_contains_actual_germ C⟩

/-- The two free fields in any such chart agree with the physical pushforwards
on nearby actual states. At a stationary point their values vanish and their
linearizations are exactly the previously computed physical tangent operators. -/
theorem physical_chart_field_laws {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (C : IdealTangentChart (actualLocus d G H k l) o)
    (i : Fin 2) (fixed : stateField d G i o=0) :
    let F := chartField C (stateField d G i)
    AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      (∀ v,fderiv ℝ F 0 v=physicalOperator pos inj G H k l o i fixed v) ∧
      ∀ᶠ x in 𝓝[actualLocus d G H k l] o,fderiv ℝ C.chart x (stateField d G i x)=(F (C.project (x-o))).val := by
  intro F
  have rate := chart_field_jet C (state_field_analytic d G i o)
  refine ⟨rate.1,?_,fun v => (rate.2 v).trans (C.retract (physicalOperator pos inj G H k l o i fixed v)),?_⟩
  · change C.project (stateField d G i (C.chart.symm 0))=0
    rw [tangent_chart_origin,fixed,map_zero]
  · exact chart_field_actual C fun x hx => realized_in_tangent (actual_field_velocity pos inj hx i)

/-- Among nonlinear monomials in weights −1 and −2, only the square of
weight −1 can resonate in the stable equation; positive weight +1 has no
nonlinear resonance with itself. -/
theorem cylinder_resonance_degrees (m n : ℕ) (nonlinear : 2≤m+n) :
    m+2*n≠1 ∧ (m+2*n=2 ↔ m=2 ∧ n=0) ∧ m+n≠1 := by omega

end
end Ericksen.Plane.CylinderModes
