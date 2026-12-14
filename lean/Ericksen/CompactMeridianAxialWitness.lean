import Ericksen.CoherentRotationReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility
open scoped ContDiff

/-- A compactly supported clock preserving the closed set supplies the ambient
two-jet germs of the original field, also for nearby starts outside the set. -/
theorem preserved_clock_flow_germs {K : Set (AugmentedIndex → ℝ)}
    {V : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ} (W : CompactFieldCutoff K V)
    (inside : ∀ t : ℝ,MapsTo (fun x => cutoffFlow W (t,x)) K K) :
    Nonempty (CompleteFlowGerms K V) :=
  ⟨⟨cutoffFlow W,inside,fun _ _ _ => (cutoff_flow_smooth W).contDiffAt,
      fun _ _ => Eventually.of_forall (cutoff_flow_zero W),
      fun t _ _ => Eventually.of_forall (cutoff_flow_inverse W t),
      fun t x hx => cutoff_original_ode_germ W t x (inside t hx)⟩⟩

/-- The compact affine action on a complete measured meridian of complex
dimension at most two has an axial zero. One actual seed supplies the Lie
bracket on the entire closure, including unattained states. -/
theorem low_dimensional_meridian_axial_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z))
    (dim : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure z)))≤2)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∃ o∈meridianStateClosure z,stateField d G 1 o=0 := by
  obtain ⟨C⟩ := meridian_closure_clocks compact rad ax
  obtain ⟨R⟩ := preserved_clock_flow_germs C.R (fun t => (closure_clock_invariance C t).1)
  obtain ⟨Z⟩ := preserved_clock_flow_germs C.Z (fun t => (closure_clock_invariance C t).2)
  exact compact_affine_axial_zero (meridianStateClosure z) ⟨z j r₀,subset_closure (show _ ∈ {x | ∃ i r : ℝ,0<r ∧ z i r=x} from ⟨j,r₀,pr,rfl⟩)⟩ compact dim _ _
    ((polynomial_velocity_smooth_all (normalizedRadialPoly d G)).of_le (by simp))
    ((polynomial_velocity_smooth_all (normalizedAxialPoly d (Real.sqrt G))).of_le (by simp))
    R Z (fun _ hx => actual_state_bracket pos inj (closed_meridian_actual pos inj pr seed rad ax hx))

/-- In complex dimension at most two a compact complete meridian with one
physical seed and nonzero pressure is a single witnessed cylinder state. -/
theorem low_dimensional_meridian_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l j r₀ : ℝ} (slope : k≠0 ∨ l≠0) (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z))
    (dim : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure z)))≤2)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∃ o,∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  obtain ⟨o,mem,zero⟩ := low_dimensional_meridian_axial_zero pos inj pr z seed compact dim rad ax
  have witness := actual_axial_slots_cylinder pos inj (closed_meridian_actual pos inj pr seed rad ax mem)
    slope (fun i => congrFun zero (.inl i))
  exact ⟨o,compact_meridian_cylinder_rigidity pos inj slope pr z seed compact mem witness rad ax⟩

end
end Ericksen.Plane.CylinderModes
