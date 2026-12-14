import Ericksen.InwardMeasuredProfile

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- The remaining local dynamical assertion in free variables. A positive-radius
trajectory converging to the fixed point of an analytic field with radial weights
−2, −1, +1 has an analytic extension as a function of radius. -/
def InwardFreeRayCapture : Prop :=
  ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (R : D → D),AnalyticAt ℝ R 0 → R 0=0 → radialSplit (fderiv ℝ R 0) →
    ∀ f : ℝ → D,Tendsto f (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt f (r⁻¹ • R (f r)) r) →
      ∃ g : ℝ → D,AnalyticAt ℝ g 0 ∧ g 0=0 ∧ f =ᶠ[𝓝[>] 0] g

/-- The free radial capture assertion suffices for the actual central ray on a
possibly singular fixed-data locus. Membership uses just one physical seed and
the radial ODE. No axial trajectory or axis regularity is assumed. -/
theorem inward_physical_ray_of_free_capture (capture : InwardFreeRayCapture)
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {x : ℝ → AugmentedIndex → ℝ} {r₀ : ℝ} (pr : 0<r₀) (seed : x r₀∈actualLocus d G H k l)
    (lim : Tendsto x (𝓝[>] 0) (𝓝 o)) (rad : ∀ r : ℝ,0<r → HasDerivAt x (r⁻¹ • stateField d G 0 (x r)) r) :
    ∃ g : ℝ → AugmentedIndex → ℝ,AnalyticAt ℝ g 0 ∧ g 0=o ∧ x =ᶠ[𝓝[>] 0] g := by
  have member : ∀ᶠ r in 𝓝[>] (0:ℝ), x r∈actualLocus d G H k l :=
    by filter_upwards [self_mem_nhdsWithin] with r hr; exact entire_radial_actual pos inj pr seed rad r hr
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto lim member
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  let f := fun r => C.project (x r-o)
  let R := chartField C (stateField d G 0)
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨ar,fixed,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  have split : radialSplit (fderiv ℝ R 0) := by
    rw [show fderiv ℝ R 0=(physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap from ContinuousLinearMap.ext der]
    exact fun v => (physical_mixed_tangent_modes pos inj mem block mix rf zf v).2.2
  have project : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,map_zero] using C.project.continuous.continuousAt.tendsto.comp (lim.sub_const o)
  have back := (tendsto_nhdsWithin_iff.mpr ⟨lim,member⟩).eventually (projected_chart_actual (C:=C))
  have ode : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt f (r⁻¹ • R (f r)) r := by
    filter_upwards [back,self_mem_nhdsWithin] with r eq hr
    simpa only [f,R,chartField,eq,map_smul,Function.comp_def] using
      C.project.hasFDerivAt.comp_hasDerivAt r ((rad r hr).sub_const o)
  obtain ⟨g,ag,origin,eq⟩ := capture _ R ar fixed split f project ode
  refine ⟨chartParam C ∘ g,(chart_param_jet C).1.comp_of_eq ag origin,?_,?_⟩
  · simpa only [Function.comp_apply,origin] using (tangent_chart_origin C : chartParam C 0=o)
  · filter_upwards [back,eq] with r b e
    exact b.symm.trans (congrArg (chartParam C) e)

end
end Ericksen.Plane.CylinderModes
