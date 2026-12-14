import Ericksen.InwardMeridianSymmetries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- A centered dilation-invariant normalized state on the positive half-plane
is read from a single unit-radius axial profile. Its center ray is constant. -/
theorem inward_center_profile {z : ℝ → ℝ → AugmentedIndex → ℝ} {c : ℝ}
    (scale : ∀ κ : ℝ,0<κ → ∀ i r : ℝ,0<r → z (c+κ*(i-c)) (κ*r)=z i r) :
    (∀ i r : ℝ,0<r → z i r=z (c+(i-c)/r) 1) ∧ ∀ r : ℝ,0<r → z c r=z c 1 := by
  constructor
  · intro i r hr
    simpa only [inv_mul_cancel₀ hr.ne',div_eq_inv_mul] using (scale r⁻¹ (inv_pos.mpr hr) i r hr).symm
  · intro r hr; simpa using scale r hr c 1 one_pos

/-- In the translation-invariant case, the actual axial velocity vanishes.
Nonzero pressure gives radial stationarity, and the inward limit identifies
the constant throughout the measured half-plane. -/
theorem inward_translation_stationary {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (slope : k≠0 ∨ l≠0) {j r₀ : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (trans : ∀ i r : ℝ,0<r → z i r=z j r) : ∀ r : ℝ,0<r → ∀ i,z i r=o := by
  have eq : (fun i => z i r₀)=fun _ => z j r₀ := funext fun i => trans i r₀ pr
  have dz := (ax r₀ pr j).deriv
  rw [eq,deriv_const] at dz
  have zero : stateField d G 1 (z j r₀)=0 := (smul_eq_zero.mp dz.symm).resolve_left (inv_ne_zero pr.ne')
  have rays := radial_fixed_propagates pr rfl (actual_axial_zero_radial pos inj seed slope zero) (fun r hr => rad r hr j)
  have same : z j =ᶠ[𝓝[>] (0:ℝ)] fun _ => z j r₀ := by filter_upwards [self_mem_nhdsWithin] with r hr; exact rays r hr
  have mark : z j r₀=o := tendsto_nhds_unique (tendsto_const_nhds.congr' same.symm) lim
  exact fun r hr i => (trans i r hr).trans ((rays r hr).trans mark)

/-- A mixed inward limit of the complete measured meridian forces either
global stationarity or a single centered dilation symmetry at every radius
and label, with a unit-radius profile and a stationary center ray. -/
theorem inward_stationary_or_centered {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l α β δ p : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ)
    (mix : β*p≠0) (zf : stateField d G 1 o=0) {j r₀ : ℝ} (pr : 0<r₀)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (seed : z j r₀∈actualLocus d G H k l)
    (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    (∀ r : ℝ,0<r → ∀ i,z i r=o) ∨
      ∃ c : ℝ,c≠j ∧ (∀ κ : ℝ,0<κ → ∀ i r : ℝ,0<r → z (c+κ*(i-c)) (κ*r)=z i r) ∧
        (∀ i r : ℝ,0<r → z i r=z (c+(i-c)/r) 1) ∧ ∀ r : ℝ,0<r → z c r=z c 1 := by
  obtain ⟨C,U,v,η,_,um,_,pe,_,rep,sh⟩ :=
    inward_measured_pressure_rigidity inward_actual_pressure_jets pos inj slope block mix zf pr seed lim rad ax
  have mid : (0:ℝ)∈Ioo (-η) η := ⟨neg_neg_of_pos pe,pe⟩
  by_cases zero : v 0=0
  · left
    have eq : z j =ᶠ[𝓝[>] (0:ℝ)] fun _ => o := by
      filter_upwards [rep] with r hr
      simpa only [add_zero,zero,smul_zero,um,show chartParam C 0=o from tangent_chart_origin C] using hr 0 mid
    obtain ⟨r,hr,hit⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and eq).exists
    have all := inward_seed_realization pos inj pr seed rad ax
    exact inward_attained_mark pos inj slope hr (hit ▸ all r hr j) hit zf rad ax
  obtain ⟨γ,I,near,shape⟩ := sh 0 mid zero
  let profile := fun r : ℝ => chartParam C (U (r • v 0))
  have tail : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈I,z (j+w) r=profile (r/(1-γ*w)) := by simpa only [sub_zero] using shape
  have action := inward_reciprocal_state_action rad ax near tail
  by_cases ng : γ=0
  · subst γ
    exact Or.inl (inward_translation_stationary pos inj slope pr seed lim rad ax (inward_all_axial_shifts action))
  · have scales := inward_all_centered_dilations ng action
    exact Or.inr ⟨j+γ⁻¹,by simpa using inv_ne_zero ng,scales,inward_center_profile scales⟩

end
end Ericksen.Plane.CylinderModes
