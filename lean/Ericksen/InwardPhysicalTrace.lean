import Ericksen.InwardScaledSector
import Ericksen.InwardBivariateTaylor

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility

/-- One actual seed suffices to keep both coordinate directions actual on the entire meridian. -/
theorem inward_seed_realization {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {j r₀ : ℝ} (pr : 0<r₀) {z : ℝ → ℝ → AugmentedIndex → ℝ} (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r∈actualLocus d G H k l :=
  fun r hr => actual_entire_axial_orbit pos inj (z:=fun i => z i r)
    (entire_radial_actual pos inj pr seed (fun v hv => rad v hv j) r hr) (ax r hr)

/-- If a ray attains its axial-stationary limit at even one positive radius, the
nonzero-pressure branch is constant on the entire meridian, including the inward end. -/
theorem inward_attained_mark {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d) (slope : k≠0 ∨ l≠0)
    {j r₀ : ℝ} (pr : 0<r₀) {z : ℝ → ℝ → AugmentedIndex → ℝ} {o}
    (seed : o∈actualLocus d G H k l) (mark : z j r₀=o) (zf : stateField d G 1 o=0)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o := by
  have rf := actual_axial_zero_radial pos inj seed slope zf
  have along := radial_fixed_propagates pr mark rf (fun r hr => rad r hr j)
  intro r hr i
  apply connected_ode_agreement (F:=fun x => r⁻¹ • stateField d G 1 x)
    (contDiff_const.smul (physical_field_contDiff d G 1)) isOpen_univ isPreconnected_univ
    (f:=fun a => z a r) (g:=fun _ => o) (mem_univ j) (along r hr) (fun a _ => ax r hr a)
    (fun a _ => by simpa only [zf,smul_zero] using hasDerivAt_const a o) (mem_univ i)

/-- Starting with an analytic extension of just the central ray, construct
the actual joint scaled patch and both rescaled equations on a full neighborhood.
The supplied measured family is defined physically only at positive radius. -/
theorem physical_scaled_trace {d G j} {o : AugmentedIndex → ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (zf : stateField d G 1 o=0) {g : ℝ → AugmentedIndex → ℝ} (an : AnalyticAt ℝ g 0)
    (mark : g 0=o) (central : z j =ᶠ[𝓝[>] 0] g)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∃ P : ℝ×ℝ → AugmentedIndex → ℝ,AnalyticAt ℝ P 0 ∧ (∀ᶠ s in 𝓝 (0:ℝ),P (0,s)=o) ∧
      (P =ᶠ[𝓝[positiveScaledSector] 0] fun q => z (j+q.1*q.2) q.1) ∧
      ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ P q (q.1,-q.2)=stateField d G 0 (P q) ∧ fderiv ℝ P q (0,1)=stateField d G 1 (P q) := by
  have tail : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i := by
    filter_upwards [self_mem_nhdsWithin] with r pr; exact ax r pr
  obtain ⟨P,ap,edge,germ⟩ := scaled_patch_of_analytic_trace (polynomial_arc_velocity _).some zf an mark central tail
  have sector := scaled_sector_agreement ap (state_field_analytic d G 1) tail germ
  exact ⟨P,ap,edge,sector,scaled_meridian_identities ap (state_field_analytic d G 0 _) (state_field_analytic d G 1 _) rad ax sector⟩

/-- The analytic scaled patch in actual coordinates projects to the free
graph at the same mark, with both free field identities on a two-sided neighborhood. -/
theorem physical_free_scaled_trace {d G H k l j} {o : AugmentedIndex → ℝ}
    (C : IdealTangentChart (actualLocus d G H k l) o)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} (actual : ∀ r : ℝ,0<r → ∀ i,z i r∈actualLocus d G H k l)
    {P : ℝ×ℝ → AugmentedIndex → ℝ} (ap : AnalyticAt ℝ P 0) (edge : ∀ᶠ s in 𝓝 (0:ℝ),P (0,s)=o)
    (same : P =ᶠ[𝓝[positiveScaledSector] 0] fun q => z (j+q.1*q.2) q.1)
    (laws : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ P q (q.1,-q.2)=stateField d G 0 (P q) ∧ fderiv ℝ P q (0,1)=stateField d G 1 (P q)) :
    let X := fun q => C.project (P q-o)
    AnalyticAt ℝ X 0 ∧ (∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0) ∧
      ((chartParam C ∘ X) =ᶠ[𝓝 0] P) ∧
      ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=chartField C (stateField d G 0) (X q) ∧
        fderiv ℝ X q (0,1)=chartField C (stateField d G 1) (X q) := by
  intro X
  have base : P 0=o := edge.self_of_nhds
  have x0 : X 0=0 := by simp [X,base]
  have aX : AnalyticAt ℝ X 0 := (C.project.analyticAt _).comp (ap.sub analyticAt_const)
  have inner : Tendsto P (𝓝[positiveScaledSector] 0) (𝓝[actualLocus d G H k l] o) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨base ▸ ap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [same,self_mem_nhdsWithin] with q eq pos
    rw [eq]; exact actual _ pos _
  have back := inward_analytic_identity ((chart_param_jet C).1.comp_of_eq aX x0) ap
    (inner.eventually (projected_chart_actual (C:=C)))
  refine ⟨aX,edge.mono (fun s h => by simp [X,h]),back,?_⟩
  filter_upwards [back,laws,ap.eventually_analyticAt] with q b h aq
  have jet : fderiv ℝ X q=C.project.comp (fderiv ℝ P q) := by
    change fderiv ℝ (C.project ∘ (fun v => P v-o)) q=_
    rw [fderiv_comp q C.project.differentiableAt (aq.differentiableAt.sub_const _),C.project.fderiv,fderiv_sub_const]
  change chartParam C (X q)=P q at b
  simp only [jet,ContinuousLinearMap.comp_apply,h.1,h.2,chartField,Function.comp_apply,b,and_self]

end
end Ericksen.Plane.CylinderModes
