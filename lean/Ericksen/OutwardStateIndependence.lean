import Ericksen.AxialLimitIsolation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology Local Frame Cartesian Compatibility

set_option maxHeartbeats 3000000 in
/-- For a globally analytic axial family, isolation of its axial-stationary moving limits
upgrades the band formula to independence of the axial label on the whole exterior.
The isolation assumption names the precise physical input used by this implication. -/
theorem physical_outward_label_independence {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o)
    {K : Set ℝ} (cv : Convex ℝ K) {k₀ : ℝ} (band : K∈𝓝 k₀) {D M : ℝ} (width : ∀ j∈K,‖j-k₀‖≤D) (hn : 0≤M)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (ray : Tendsto (z k₀) atTop (𝓝 o))
    (bd : ∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹)
    (hm : ∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (axial : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j)
    (isol : isolatedAxialLimits z (stateField d G 1) o) :
    ∀ᶠ r in atTop,∀ j,z j r=z k₀ r := by
  obtain ⟨F,Q,af,ofix,⟨U,nu,loc⟩,law⟩ := physical_outward_axial_rigidity pos inj mem block mix rf zf C
  obtain ⟨cut,α,β,v,_,rep⟩ := law K k₀ D M z cv (mem_of_mem_nhds band) width hn ray bd hm rad
    (axial.mono fun r h j _ => h j)
  let P := chartParam C ∘ F
  have smooth : AnalyticAt ℝ P 0 := ((chart_param_jet C).1.comp_of_eq af ofix)
  have mark : P 0=o := by simp [P,ofix,chartParam,tangent_chart_origin]
  have central : ∀ᶠ r in atTop,∀ᶠ j in 𝓝 k₀,z j r=P (stableExteriorRay Q α (β+j • v) r) := by
    filter_upwards [eventually_gt_atTop cut] with r hr
    filter_upwards [band] with j hj
    exact rep j hj r hr
  have v0 := fast_slope_zero_of_isolation smooth mark nu loc Q α β v k₀ labels axial
    (fun x => (state_field_analytic d G 1 x).continuousAt) isol central
  filter_upwards [central,labels] with r around ha
  have equal : (fun j => z j r) =ᶠ[𝓝 k₀] (fun _ => z k₀ r) := by
    have h := around.self_of_nhds
    filter_upwards [around] with j hj
    simpa only [v0,smul_zero,add_zero] using hj.trans (by simpa only [v0,smul_zero,add_zero] using h.symm)
  have glob := (show AnalyticOnNhd ℝ (fun j => z j r) univ from fun j _ => ha j).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ k₀) equal
  exact fun j => glob (mem_univ j)
end
end Ericksen.Plane.CylinderModes
