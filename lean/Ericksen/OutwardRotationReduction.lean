import Ericksen.IsolatedRadialMark

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology Local Frame Cartesian Compatibility

set_option maxHeartbeats 3000000 in
/-- Reduce exterior label independence to realization of nearby moving stationary
limits and the implication from actual axial stationarity to radial stationarity. -/
theorem physical_outward_reduction {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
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
    (realize : ∀ᶠ x in 𝓝 o,movingAxialLimit z x → stateField d G 1 x=0 → x∈actualLocus d G H k l)
    (fixed : ∀ᶠ x in 𝓝[actualLocus d G H k l] o,stateField d G 1 x=0 → stateField d G 0 x=0) :
    ∀ᶠ r in atTop,∀ j,z j r=z k₀ r := by
  have isolated := physical_radial_fixed_isolated pos inj mem block mix rf zf C
  exact physical_outward_label_independence pos inj mem block mix rf zf C cv band width hn z ray bd hm rad labels axial
    (isolate_realized_stationary_limits realize fixed isolated)

end
end Ericksen.Plane.CylinderModes
