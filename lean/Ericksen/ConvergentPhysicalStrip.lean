import Ericksen.AnalyticInwardCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- A single actual seed and convergence of the central ray give an analytic
extension of its normalized physical state at the mixed axial-stationary mark. -/
theorem inward_convergent_physical_ray
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {x : ℝ → AugmentedIndex → ℝ} {r₀ : ℝ} (pr : 0<r₀) (seed : x r₀∈actualLocus d G H k l)
    (lim : Tendsto x (𝓝[>] 0) (𝓝 o)) (rad : ∀ r : ℝ,0<r → HasDerivAt x (r⁻¹ • stateField d G 0 (x r)) r) :
    ∃ g : ℝ → AugmentedIndex → ℝ,AnalyticAt ℝ g 0 ∧ g 0=o ∧ x =ᶠ[𝓝[>] 0] g := by
  exact inward_physical_ray_of_free_capture inward_free_ray_capture pos inj slope block mix zf pr seed lim rad

/-- A convergent central ray gives a jointly analytic physical strip of fixed axial width and a uniform linear rate. -/
theorem inward_convergent_physical_strip {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o)) :
    ∃ (P : ℝ×ℝ → AugmentedIndex → ℝ) (δ M : ℝ), AnalyticAt ℝ P 0 ∧ (∀ w,P (0,w)=o) ∧
      0<δ ∧ 0≤M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,z (j+w) r=P (r,w) ∧ dist (z (j+w) r) o≤M*r := by
  obtain ⟨g,ag,gm,trace⟩ := inward_convergent_physical_ray pos inj slope block mix zf pr seed lim (fun r hr => rad r hr j)
  exact inward_physical_analytic_strip pos inj slope block mix zf pr seed rad ax ag gm trace

/-- From central-ray convergence alone the normalized meridian is stationary, or has two-sided linear rate and a uniform quadratic first-profile error on a fixed interval. -/
theorem inward_convergent_rate_dichotomy {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o)) :
    (∀ r : ℝ,0<r → ∀ i,z i r=o) ∨
    ∃ (v : ℝ → AugmentedIndex → ℝ) (η c M K : ℝ),0<η ∧ 0<c ∧ 0≤K ∧
      AnalyticOnNhd ℝ v (Ioo (-η) η) ∧ v 0≠0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,c*r≤dist (z (j+w) r) o ∧ dist (z (j+w) r) o≤M*r ∧
        ‖z (j+w) r-o-r • v w‖≤K*r^2 := by
  obtain ⟨g,ag,gm,trace⟩ := inward_convergent_physical_ray pos inj slope block mix zf pr seed lim (fun r hr => rad r hr j)
  exact inward_rate_dichotomy pos inj slope block mix zf pr seed rad ax ag gm trace

end
end Ericksen.Plane.CylinderModes
