import Ericksen.InwardCriticalReduction
import Ericksen.MeridianRankCriterion
import Ericksen.ExteriorPhysicalRigidity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- An actual point on a centered unit profile is axially stationary at each
noncentral label. Only the field identity at that one label is needed. -/
theorem centered_off_center_critical {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l i c} {p : ℝ → AugmentedIndex → ℝ} (actual : p i∈actualLocus d G H k l)
    (slope : k≠0 ∨ l≠0) (ne : i≠c) (ax : HasDerivAt p (stateField d G 1 (p i)) i)
    (rel : stateField d G 0 (p i)=(-(i-c)) • stateField d G 1 (p i)) :
    deriv p i=0 :=
  ax.deriv.trans (actual_nonzero_pencil_stationary pos inj actual slope (neg_ne_zero.mpr (sub_ne_zero.mpr ne)) rel).2

/-- The preceding checkpoint's specified centered-profile proposition, at
its exact original type. The label c+1 always supplies a critical point. -/
theorem inward_centered_physical_critical : InwardCenteredProfileCritical := by
  intro d pos inj G H k l a b h δ o slope _ _ _ j r₀ pr z seed _ rad ax c _ _ rel
  have all := inward_seed_realization pos inj pr seed rad ax
  refine ⟨c+1,centered_off_center_critical pos inj (p:=fun t => z t 1) (all 1 one_pos (c+1))
    slope (by linarith : c+1≠c) (by simpa using ax 1 one_pos (c+1)) (rel _)⟩

/-- A complete meridian with one actual seed and one mixed, axially stationary
inward ray limit is constant with a regular cylinder witness at every label and radius. -/
theorem inward_half_plane_cylinder_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0)
    (zf : stateField d G 1 o=0) {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) :=
  inward_rigidity_of_profile_critical inward_centered_physical_critical pos inj slope block mix zf pr z seed lim rad ax

/-- For either radial end, convergence of one fixed label gives the same
global stationarity and physical cylinder witnesses under the measured meridian hypotheses. -/
theorem either_end_half_plane_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0)
    (zf : stateField d G 1 o=0) {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l)
    (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o) ∨ Tendsto (z j) atTop (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  rcases lim with inn|out
  · exact inward_half_plane_cylinder_rigidity pos inj slope block mix zf pr z seed inn rad ax
  have flat := outward_half_plane_rigidity pos inj slope block mix zf pr z out seed rad ax
  have all := inward_seed_realization pos inj pr seed rad ax
  exact fun r hr i => ⟨flat r hr i,actual_axial_slots_cylinder pos inj (all r hr i) slope
    (fun j => by rw [flat r hr i,zf]; rfl)⟩

end
end Ericksen.Plane.CylinderModes
