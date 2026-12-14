import Ericksen.InwardCenteredProfile

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- The remaining centered case of inward rigidity. In the one-dimensional
unit-radius profile it suffices to find a single critical label. The germ is
actual at one positive seed and the original fixed-data equations hold on the
positive half-plane. The general mixed block is retained. -/
def InwardCenteredProfileCritical : Prop :=
  ∀ {d : V},(∀ i,0<d i) → Function.Injective d → ∀ {G H k l a b h δ : ℝ} {o},
    (k≠0 ∨ l≠0) → cylindricalMatrix d G o=mixedStrainBlock a b h δ → h≠0 →
    stateField d G 1 o=0 → ∀ {j r₀ : ℝ},0<r₀ → ∀ z : ℝ → ℝ → AugmentedIndex → ℝ,
    z j r₀∈actualLocus d G H k l → Tendsto (z j) (𝓝[>] 0) (𝓝 o) →
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r) →
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) →
    ∀ c : ℝ,c≠j → (∀ i r : ℝ,0<r → z i r=z (c+(i-c)/r) 1) →
    (∀ i,stateField d G 0 (z i 1)=(-(i-c)) • stateField d G 1 (z i 1)) →
    ∃ i : ℝ,deriv (fun t => z t 1) i=0

/-- The centered critical-label statement suffices for stationarity throughout
the complete physical meridian and for a regular cylinder witness at every
measured state under the original mixed inward-ray hypotheses. -/
theorem inward_rigidity_of_profile_critical (closed : InwardCenteredProfileCritical)
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l a b h δ : ℝ} {o}
    (slope : k≠0 ∨ l≠0) (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0)
    (zf : stateField d G 1 o=0) {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  have cases := inward_centered_profile_obligation pos inj slope block mix zf pr z seed lim rad ax
  have flat := cases.resolve_right (by
    rintro ⟨c,ne,profile,reg⟩
    obtain ⟨i,zero⟩ := closed pos inj slope block mix zf pr z seed lim rad ax c ne profile (fun i => (reg i).2)
    exact (reg i).1 zero)
  have all := inward_seed_realization pos inj pr seed rad ax
  intro r hr i
  exact ⟨flat r hr i,actual_axial_slots_cylinder pos inj (all r hr i) slope (fun a => by rw [flat r hr i,zf]; rfl)⟩

end
end Ericksen.Plane.CylinderModes
