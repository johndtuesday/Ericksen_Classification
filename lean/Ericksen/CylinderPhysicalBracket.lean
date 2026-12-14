import Ericksen.CylinderStateLocus
import Ericksen.CylinderTangentWeights

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- The normalized radial and axial operators preserve the ideal tangent of the
actual fixed-data locus at a zero of the respective field. -/
theorem physical_tangent_preserved {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p : AugmentedIndex → ℝ} (i : Fin 2) (fixed : stateField d G i p=0) :
    ∀ u∈idealTangent (actualLocus d G H k l) p,
      fderiv ℝ (stateField d G i) p u∈idealTangent (actualLocus d G H k l) p := by
  apply fixed_field_preserves (state_field_analytic d G i p) fixed
  exact mem_of_superset self_mem_nhdsWithin (fun _ hx => realized_in_tangent (actual_field_velocity pos inj hx i))

/-- The actual state linearizations, restricted to the full ideal tangent at a fixed point. -/
def physicalOperator {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex → ℝ) (i : Fin 2) (fixed : stateField d G i p=0) :=
  tangentOperator (actualLocus d G H k l) p (stateField d G i) (physical_tangent_preserved pos inj i fixed)

/-- At a common zero the physical operators satisfy BA-AB=B on the entire
ideal tangent. A radial reading, a global meridian, an immersion, and a family
integrating an arbitrary tangent vector are unnecessary for this conclusion. -/
theorem physical_operator_bracket {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex → ℝ) (rf : stateField d G 0 p=0) (zf : stateField d G 1 p=0) :
    let A := physicalOperator pos inj G H k l p 0 rf
    let B := physicalOperator pos inj G H k l p 1 zf
    ∀ u, B (A u)-A (B u)=B u := by
  intro A B u
  apply Subtype.ext
  exact ideal_bracket_at_fixed (state_field_analytic d G 0 p) (state_field_analytic d G 1 p) rf zf
    (mem_of_superset self_mem_nhdsWithin (fun _ hx => actual_state_bracket pos inj hx)) u.property

/-- With the physical bracket derived, one faithful radial reading suffices for
the full weight splitting, annihilation of both extreme spaces and square zero. -/
theorem physical_tangent_modes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex → ℝ) (rf : stateField d G 0 p=0) (zf : stateField d G 1 p=0) :
    let A := physicalOperator pos inj G H k l p 0 rf
    let B := physicalOperator pos inj G H k l p 1 zf
    TangentReading A → ∀ u, B (B u)=0 ∧ (A u=(-2:ℝ) • u ∨ A u=u → B u=0) ∧
      ∃ x y z, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z := by
  intro A B h u
  have br := physical_operator_bracket pos inj G H k l p rf zf
  exact ⟨axial_square_zero h B br u,axial_kills_extremes h B br,tangent_splits h u⟩

end
end Ericksen.Plane.CylinderModes
