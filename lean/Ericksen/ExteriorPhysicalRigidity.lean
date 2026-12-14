import Ericksen.RadialActualContinuation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- A single limiting physical ray, its eventual membership, radial equations on its unit
band and the complete axial equation force exact exterior stationarity. -/
theorem exterior_physical_state {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (zf : stateField d G 1 o=0) {k₀ : ℝ} (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (ray : Tendsto (z k₀) atTop (𝓝 o)) (hm : ∀ᶠ r in atTop,z k₀ r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,∀ j∈Ioo (k₀-1) (k₀+1),HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (axial : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j) :
    ∀ᶠ r in atTop,∀ j,z j r=o := by
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto ray hm
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  have rf := actual_axial_zero_radial pos inj mem slope zf
  let K := Ioo (k₀-1) (k₀+1)
  have center : k₀∈K := ⟨by linarith,by linarith⟩
  have band : K∈𝓝 k₀ := isOpen_Ioo.mem_nhds center
  have width (j) (hj : j∈K) : ‖j-k₀‖≤1 := by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  obtain ⟨M,hn,bd⟩ := exterior_unit_axial_bound (polynomial_velocity_smooth_all _) ray axial
  have onBand : ∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l := by
    filter_upwards [hm,axial] with r base law j _
    exact actual_entire_axial_orbit pos inj (z:=fun i => z i r) base law j
  have fixed : ∀ᶠ x in 𝓝[actualLocus d G H k l] o,stateField d G 1 x=0 → stateField d G 0 x=0 := by
    filter_upwards [self_mem_nhdsWithin] with x actual
    exact actual_axial_zero_radial pos inj actual slope
  have isol := isolate_realized_stationary_limits
    (Eventually.of_forall fun x hx _ => actual_moving_limit pos inj hm axial hx) fixed
    (physical_radial_fixed_isolated pos inj mem block mix rf zf C)
  obtain ⟨F,Q,af,ofix,⟨U,nu,loc⟩,law⟩ := physical_outward_axial_rigidity pos inj mem block mix rf zf C
  obtain ⟨cut,α,β,v,_,rep⟩ := law K k₀ 1 M z (convex_Ioo _ _) center width hn ray bd onBand rad
    (axial.mono fun r h j _ => h j)
  let P := chartParam C ∘ F
  have smooth : AnalyticAt ℝ P 0 := ((chart_param_jet C).1.comp_of_eq af ofix)
  have mark : P 0=o := by simp [P,ofix,chartParam,tangent_chart_origin]
  have central : ∀ᶠ r in atTop,∀ᶠ j in 𝓝 k₀,z j r=P (stableExteriorRay Q α (β+j • v) r) := by
    filter_upwards [eventually_gt_atTop cut] with r hr
    filter_upwards [band] with j hj
    exact rep j hj r hr
  have v0 := fast_slope_zero_of_axial_ode smooth mark nu loc Q α β v k₀ axial
    (state_field_analytic d G 1) isol central
  apply exterior_state_of_label_independence pos inj slope ray hm (rad.mono fun _ h => h k₀ center) (axial.mono fun _ h => h k₀)
  filter_upwards [central,axial] with r around ha
  have equal : (fun j => z j r) =ᶠ[𝓝 k₀] (fun _ => z k₀ r) := by
    have h := around.self_of_nhds
    filter_upwards [around] with j hj
    simpa only [v0,smul_zero,add_zero] using hj.trans (by simpa only [v0,smul_zero,add_zero] using h.symm)
  have zero : r⁻¹ • stateField d G 1 (z k₀ r)=0 :=
    (ha k₀).deriv.symm.trans (equal.deriv_eq.trans (deriv_const _ _))
  have glob := connected_ode_agreement (F:=fun x => r⁻¹ • stateField d G 1 x)
    (contDiff_const.smul (physical_field_contDiff d G 1)) isOpen_univ isPreconnected_univ
    (f:=fun j => z j r) (g:=fun _ => z k₀ r) (mem_univ k₀) rfl
    (fun t _ => ha t) (fun t _ => by simpa only [zero] using hasDerivAt_const t (z k₀ r))
  exact fun j => glob (mem_univ j)

/-- On the whole positive half-plane, one physical seed and one outward
mixed axial-stationary limit force all twenty entries to be constant. -/
theorem outward_half_plane_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (zf : stateField d G 1 o=0) {k₀ r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (ray : Tendsto (z k₀) atTop (𝓝 o)) (seed : z k₀ r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ j,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ j,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z j r)) j) :
    ∀ r : ℝ,0<r → ∀ j,z j r=o := by
  have hm := (eventually_gt_atTop (0:ℝ)).mono (entire_radial_actual pos inj pr seed (fun u hu => rad u hu k₀))
  have tail := exterior_physical_state pos inj slope block mix zf z ray hm
    ((eventually_gt_atTop (0:ℝ)).mono fun r hr j _ => rad r hr j) ((eventually_gt_atTop (0:ℝ)).mono ax)
  obtain ⟨R,eq,hR⟩ := (tail.and (eventually_gt_atTop (0:ℝ))).exists
  have rf := actual_axial_zero_radial pos inj ((actual_locus_closed pos inj G H k l).mem_of_tendsto ray hm) slope zf
  exact fun r hr j => radial_fixed_propagates hR (eq j) rf (fun u hu => rad u hu j) r hr

end
end Ericksen.Plane.CylinderModes
