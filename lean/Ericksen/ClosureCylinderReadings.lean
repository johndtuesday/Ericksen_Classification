import Ericksen.MeridianOneLimitRigidity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- Geometric input for using an unlabelled physical cylinder in the closure.
The entries are those of the actual signed meridian ruler at the given state. -/
def CylinderStationaryReadings : Prop :=
  ∀ {d : V},(∀ i,0<d i) → Function.Injective d → ∀ {G H k l : ℝ} {o},
    (k≠0 ∨ l≠0) → cylinderWitnessMark d G H k l o →
      stateField d G 1 o=0 ∧ ∃ a b h δ : ℝ,h≠0 ∧ cylindricalMatrix d G o=mixedStrainBlock a b h δ

/-- Given the geometric reading of a marked cylinder, a witness anywhere in
the compact orbit closure classifies the complete meridian with that same state. -/
theorem compact_meridian_from_cylinder_readings (read : CylinderStationaryReadings)
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l : ℝ}
    (slope : k≠0 ∨ l≠0) {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z))
    {o} (lim : o∈meridianStateClosure z) (witness : cylinderWitnessMark d G H k l o)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  obtain ⟨zf,a,b,h,δ,mix,block⟩ := read pos inj slope witness
  exact compact_meridian_one_limit_rigidity pos inj slope block mix zf pr z seed compact lim rad ax

end
end Ericksen.Plane.CylinderModes
