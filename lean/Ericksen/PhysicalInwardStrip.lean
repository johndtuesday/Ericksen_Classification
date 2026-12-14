import Ericksen.InwardZeroAmplitude
import Ericksen.InwardCentralAmplitude
import Ericksen.InwardClockGrowth
import Ericksen.InwardAmplitudeDynamics

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A linear rate on one fixed centered strip implies the archived uniform
convergence statement on that same interval in physical labels. -/
theorem inward_uniform_of_linear_bound {z : ℝ → ℝ → E} {j : ℝ} {o : E} {δ M : ℝ}
    (tail : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,dist (z (j+w) r) o≤M*r) :
    ∀ ε : ℝ,0<ε → ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i∈Ioo (j-δ) (j+δ),dist (z i r) o<ε := by
  intro ε ep
  have lim : Tendsto (fun r : ℝ => M*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).const_mul M).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [tail,lim.eventually (gt_mem_nhds ep)] with r bound small i hi
  have hw : i-j∈Ioo (-δ) δ := ⟨by linarith [hi.1],by linarith [hi.2]⟩
  simpa only [add_sub_cancel] using (bound (i-j) hw).trans_lt small

/-- Physical fixed-width approach from a regular central trace and the
coefficient comparison for the two analytic free-field equations. -/
theorem physical_inward_fixed_width {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {g : ℝ → AugmentedIndex → ℝ} (ag : AnalyticAt ℝ g 0) (gm : g 0=o) (trace : z j =ᶠ[𝓝[>] 0] g)
    (compare : InwardCoefficientComparison (idealTangent (actualLocus d G H k l) o)) :
    ∃ δ M : ℝ,0<δ ∧ 0≤M ∧ (∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,dist (z (j+w) r) o≤M*r) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i∈Ioo (j-δ) (j+δ),dist (z i r) o<ε := by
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
  obtain ⟨diagonal,axial⟩ := compare X _ _ p u v hp hu hv fixR fixZ zero laws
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
  obtain ⟨Q,δ,M,_,dp,mp,strip⟩ := inward_strip_of_taylor_equations (chart_param_jet C).1
    (show chartParam C 0=o from tangent_chart_origin C) inject rec hJ hK bound source (state_field_analytic d G 1) axes
  have rate := strip.mono fun _ hr w hw => (hr w hw).2
  exact ⟨δ,M,dp,mp,rate,inward_uniform_of_linear_bound rate⟩

end
end Ericksen.Plane.CylinderModes
