import Ericksen.InwardActualTaylorEquations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility

/-- One analytic central trace gives a joint analytic extension of all measured state
components across a fixed physical interval and uniform O(r) approach to its constant edge. -/
theorem inward_physical_analytic_strip {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {g : ℝ → AugmentedIndex → ℝ} (ag : AnalyticAt ℝ g 0) (gm : g 0=o) (trace : z j =ᶠ[𝓝[>] 0] g) :
    ∃ (P : ℝ×ℝ → AugmentedIndex → ℝ) (δ M : ℝ), AnalyticAt ℝ P 0 ∧ (∀ w,P (0,w)=o) ∧
      0<δ ∧ 0≤M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,z (j+w) r=P (r,w) ∧ dist (z (j+w) r) o≤M*r := by
  have all := inward_seed_realization pos inj pr seed rad ax
  have mem : o∈actualLocus d G H k l := by
    apply (actual_locus_closed pos inj G H k l).mem_of_tendsto (f:=z j) (b:=𝓝[>] (0:ℝ))
    · exact ((gm ▸ ag.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' trace.symm
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  obtain ⟨P,ap,edge,sector,eqs⟩ := physical_scaled_trace zf ag gm trace rad ax
  let X := fun q => C.project (P q-o)
  obtain ⟨aX,zero,back,laws⟩ := physical_free_scaled_trace C all ap edge sector eqs
  obtain ⟨p,hp⟩ := aX
  have source := scaled_reading_of_joint_taylor (X:=X) hp ((back.filter_mono nhdsWithin_le_nhds).trans sector)
  obtain ⟨ar,fixR,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  obtain ⟨az,fixZ,_,_⟩ := physical_chart_field_laws pos inj C 1 zf
  obtain ⟨u,hu⟩ := ar
  obtain ⟨v,hv⟩ := az
  obtain ⟨diagonal,axial⟩ := inward_coefficient_comparison (D:=idealTangent (actualLocus d G H k l) o) X _ _ p u v hp hu hv fixR fixZ zero laws
  have rec := InwardTaylorEquations.mk (inward_edge_coefficients hp zero) diagonal axial
  let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  have split : radialSplit A := fun w => (physical_mixed_tangent_modes pos inj mem block mix rf zf w).2.2
  have inject : Function.Injective (fderiv ℝ (chartField C (stateField d G 0)) 0) := by
    rw [show fderiv ℝ (chartField C (stateField d G 0)) 0=A from ContinuousLinearMap.ext der]
    exact (radialGeneratorEquiv A split).injective
  obtain ⟨J,L,hJ,hL,bd⟩ := inward_coefficient_majorant p hp.radius_pos
  obtain ⟨K,hK,bound⟩ := inward_product_majorant hJ hL hL bd
  have axes : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact ax r hr
  obtain ⟨Q,δ,M,qAn,dp,mp,strip⟩ := inward_strip_of_taylor_equations (chart_param_jet C).1
    (show chartParam C 0=o from tangent_chart_origin C) inject rec hJ hK bound source (state_field_analytic d G 1) axes
  let extn := fun q : ℝ×ℝ => chartParam C (q.1 • Q q)
  have an : AnalyticAt ℝ extn 0 := (chart_param_jet C).1.comp_of_eq (analyticAt_fst.smul qAn) (by simp)
  exact ⟨extn,δ,M,an,fun w => by simpa only [extn,zero_smul] using (tangent_chart_origin C : chartParam C 0=o),dp,mp,strip⟩

end
end Ericksen.Plane.CylinderModes
