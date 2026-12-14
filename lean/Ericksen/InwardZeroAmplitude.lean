import Ericksen.InwardTraceUniqueness

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- On the nonzero-pressure mixed branch an analytic central trace with zero
first derivative forces stationarity throughout the physical half-plane. This
subcase uses neither an unstable chart nor a bivariate coefficient comparison. -/
theorem inward_zero_amplitude {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {g : ℝ → AugmentedIndex → ℝ} (ag : AnalyticAt ℝ g 0) (gm : g 0=o) (tangent : deriv g 0=0)
    (trace : z j =ᶠ[𝓝[>] 0] g) : ∀ r : ℝ,0<r → ∀ i,z i r=o := by
  have all := inward_seed_realization pos inj pr seed rad ax
  have lim : Tendsto (z j) (𝓝[>] 0) (𝓝[actualLocus d G H k l] o) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((gm ▸ ag.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' trace.symm,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto (lim.mono_right nhdsWithin_le_nhds) (lim.eventually self_mem_nhdsWithin)
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  let f := fun r => C.project (g r-o)
  let R := chartField C (stateField d G 0)
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨ar,rzero,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  have split : radialSplit A := fun v => (physical_mixed_tangent_modes pos inj mem block mix rf zf v).2.2
  have lR : HasStrictFDerivAt R A 0 := (ContinuousLinearMap.ext der : fderiv ℝ R 0=A) ▸ ar.hasStrictFDerivAt
  have an : AnalyticAt ℝ f 0 := (C.project.analyticAt _).comp (ag.sub analyticAt_const)
  have base : f 0=0 := by simp [f,gm]
  have dz : HasDerivAt f 0 0 := by
    have df := C.project.hasFDerivAt.comp_hasDerivAt 0 (ag.differentiableAt.hasDerivAt.sub_const o)
    simpa only [tangent,map_zero,Function.comp_def] using df
  have back := lim.eventually (projected_chart_actual (C:=C))
  have ode : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt f (r⁻¹ • R (f r)) r := by
    filter_upwards [back,trace,(eventually_nhdsWithin_iff.mp trace).eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r agree e localEq hr
    have eq : z j =ᶠ[𝓝 r] g := by
      filter_upwards [localEq,isOpen_Ioi.mem_nhds hr] with t h ht; exact h ht
    have D := C.project.hasFDerivAt.comp_hasDerivAt r (((rad r hr j).congr_of_eventuallyEq eq.symm).sub_const o)
    simpa only [f,R,chartField,Function.comp_def,←e,agree,map_smul] using D
  have fz : R 0=0 := rzero
  have flat := inward_trace_unique lR split an (analyticAt_const (v:=(0:_))) base rfl
    (dz.deriv.trans (deriv_const _ _).symm) ode (Eventually.of_forall fun r => by simpa only [fz,smul_zero] using hasDerivAt_const r (0:idealTangent (actualLocus d G H k l) o))
  obtain ⟨r,rr,h⟩ := (show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r ∧ z j r=o by
    filter_upwards [back,flat.filter_mono nhdsWithin_le_nhds,trace,self_mem_nhdsWithin] with r b zero eq hr
    have v : C.project (z j r-o)=0 := eq ▸ zero
    exact ⟨hr,b.symm.trans ((congrArg (chartParam C) v).trans (tangent_chart_origin C))⟩).exists
  exact inward_attained_mark pos inj slope rr mem h zf rad ax

end
end Ericksen.Plane.CylinderModes
