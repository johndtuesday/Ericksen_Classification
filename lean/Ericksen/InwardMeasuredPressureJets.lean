import Ericksen.InwardPhysicalPressureModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- Remaining physical calculation: on any fixed-width captured patch based at
a mixed axial zero, the two normalized strain readings and their actual axial
derivatives obey the volume, Schur, trace and two longitudinal coefficient equations. -/
def InwardMeasuredPressureJets : Prop :=
  ∀ {d : V},(∀ i,0<d i) → Function.Injective d → ∀ {G H k l α β δ p : ℝ} {o},
    (k≠0 ∨ l≠0) → cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ → β*p≠0 →
    stateField d G 1 o=0 → ∀ {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ},0<r₀ →
    z j r₀∈actualLocus d G H k l → Tendsto (z j) (𝓝[>] 0) (𝓝 o) →
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r) →
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) →
    ∀ (C : IdealTangentChart (actualLocus d G H k l) o),
    let A := fderiv ℝ (chartField C (stateField d G 0)) 0
    ∀ (U : growingSpace A → idealTangent (actualLocus d G H k l) o) (v : ℝ → growingSpace A) {η : ℝ},
    AnalyticAt ℝ U 0 → U 0=0 → fderiv ℝ U 0=(growingSpace A).subtypeL →
    0<η → AnalyticOnNhd ℝ v (Ioo (-η) η) →
    (∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,z (j+w) r=chartParam C (U (r • v w))) →
    let T := inwardModePair C β δ p
    let E := fun w => (T (v w)).1
    let b := fun w => (T (v w)).2
    ∀ w∈Ioo (-η) η,∃ K J,InwardPressureJet (α/δ) (β/δ) p (E w) (b w) K J (deriv E w) (deriv b w)

/-- Given the physical second-order pressure calculation, every captured nonzero
amplitude germ reconstructs the actual state with reciprocal affine axial scaling.
The law uses the two measured strain modes and a single constant at each base label. -/
theorem inward_measured_pressure_rigidity (jets : InwardMeasuredPressureJets)
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l α β δ p : ℝ} {o}
    (slope : k≠0 ∨ l≠0) (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ)
    (mix : β*p≠0) (zf : stateField d G 1 o=0) {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ}
    (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∃ C : IdealTangentChart (actualLocus d G H k l) o,
    let A := fderiv ℝ (chartField C (stateField d G 0)) 0
    ∃ (U : growingSpace A → idealTangent (actualLocus d G H k l) o) (v : ℝ → growingSpace A) (η : ℝ),
      AnalyticAt ℝ U 0 ∧ U 0=0 ∧ fderiv ℝ U 0=(growingSpace A).subtypeL ∧
      0<η ∧ AnalyticOnNhd ℝ v (Ioo (-η) η) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,z (j+w) r=chartParam C (U (r • v w))) ∧
      ∀ t∈Ioo (-η) η,v t≠0 → ∃ (γ : ℝ) (I : Set ℝ),I∈𝓝 t ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈I,
        z (j+w) r=chartParam C (U ((r/(1-γ*(w-t))) • v t)) := by
  obtain ⟨C,U,v,Q,η,au,mark,tan,ep,av,ode,rep⟩ :=
    inward_physical_amplitude_law pos inj slope block mix zf pr seed rad ax lim
  have all := inward_seed_realization pos inj pr seed rad ax
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto lim
    (show ∀ᶠ r in 𝓝[>] (0:ℝ),z j r∈actualLocus d G H k l by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j)
  have rf := actual_axial_zero_radial pos inj mem slope zf
  let T := inwardModePair C β δ p
  obtain ⟨aPos,cPos,det⟩ := inward_physical_pressure_range pos inj mem block
  have ti := inward_physical_mode_pair_injective pos inj mem block mix rf zf C
  have measured := jets pos inj slope block mix zf pr seed lim rad ax C U v au mark tan ep av rep
  refine ⟨C,U,v,η,au,mark,tan,ep,av,rep,?_⟩
  intro t ht ne
  have near := isOpen_Ioo.mem_nhds ht
  obtain ⟨γ,_,shape⟩ := inward_pressure_amplitude_formula aPos cPos (right_ne_zero_of_mul mix) det T ti (av t ht) ne
    (by filter_upwards [near] with w hw; exact ode w hw) (by
      filter_upwards [near] with w hw
      obtain ⟨K,J,h⟩ := measured w hw
      exact ⟨K,J,_,_,h⟩)
  refine ⟨γ,_,shape.and near,?_⟩
  filter_upwards [rep] with r hr w hw
  obtain ⟨h,hw⟩ := hw
  simpa only [h,smul_smul,div_eq_mul_inv] using hr w hw

end
end Ericksen.Plane.CylinderModes
