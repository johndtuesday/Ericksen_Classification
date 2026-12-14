import Ericksen.TwoClockDevelopment

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility

/-- The fixed-angular-speed rotation level holds at every actual normalized
mark, without any pressure sign or pre-existing whole-plane solution. -/
theorem actual_rotation_level {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    meridianBlocks x∈rotationLevel d (Real.sqrt G) := by
  obtain ⟨w,one,state,vel,_⟩ := actual_unit_mark pos inj mem
  have expansion := chart_velocity_material_value w.frame w.material w.spatial 1 one_pos pos inj w.matched
  rw [vel] at expansion
  have speed := (measured_ruler_readback _ (radius_ruler_mark w.frame one_pos pos inj).2.1.2.2.1 _ _ expansion).2
  have rad := w.measured
  rw [one,one_pow,one_mul] at rad
  have sg : 0≤G := w.material_norm ▸ Finset.sum_nonneg (fun i _ => mul_self_nonneg (w.material.spin i))
  have ker := physical_meridian_killing_kernel w.frame w.material w.spatial _ 1 one_pos pos inj w.matched expansion
  have dil : dilation 1 w.frame.state=w.frame.state := by ext i; simp [dilation]
  obtain ⟨_,base,_,_,sys⟩ := w.frame.system pos inj
  refine ⟨state ▸ sys.state_mem_scaled base,?_,?_⟩
  · rw [Real.sq_sqrt sg]; exact speed.symm.trans rad
  · rw [dil] at ker; simpa only [div_one,state] using ker

/-- A uniform bound on the nine normalized bracket coordinates of any set
of actual states yields one compact trap in all twenty coordinates. -/
theorem compact_trap_of_bracket_bound {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l M : ℝ} {S : Set (AugmentedIndex → ℝ)} (actual : S⊆actualLocus d G H k l)
    (bound : ∀ x∈S,‖brackets (meridianBlocks x).1‖≤M) : IsCompact (closure S) := by
  have spec : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  have band := compact_rotation_band d (fixed_spectrum_isolated_brackets d spec) (Real.sqrt G) (le_max_left 0 M)
  have ct : Continuous realAugmentedPoint := continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  apply (band.image ct).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (band.image ct).isClosed
  intro x hx
  exact ⟨meridianBlocks x,⟨actual_rotation_level pos inj (actual hx),(bound x hx).trans (le_max_right ..)⟩,
    funext fun i => by cases i <;> rfl⟩

/-- The intrinsic finite endpoints used for one local rotation mark, in the
order axial then radial with both times signed. -/
def rotationEndpoints (d : V) (G H k l : ℝ) (x : AugmentedIndex → ℝ) :=
  finiteMeridianStates (actualLocus d G H k l) (stateField d G 0) (stateField d G 1) x

/-- Finite original-equation endpoints stay on the specified physical locus. -/
theorem rotation_endpoints_actual {d : V} {G H k l x} :
    rotationEndpoints d G H k l x ⊆ actualLocus d G H k l := by
  rintro _ ⟨_,_,t,f,_,rfl,law⟩; exact (law t right_mem_uIcc).1

/-- A bracket bound on finite axial-then-radial endpoints through a single
actual mark constructs a bounded solution on the whole half-plane at its
specified radius. Neither a dimension bound nor a pressure sign is required. -/
theorem develop_rotation_from_finite_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) {r₀ : ℝ} (pr : 0<r₀)
    (bound : ∃ M : ℝ,∀ p∈rotationEndpoints d G H k l x,‖brackets (meridianBlocks p).1‖≤M) :
    ∃ z : ℝ → ℝ → AugmentedIndex → ℝ,z 0 r₀=x ∧ IsCompact (meridianStateClosure z) ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r) ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) := by
  obtain ⟨M,bd⟩ := bound
  have comp := compact_trap_of_bracket_bound pos inj rotation_endpoints_actual bd
  obtain ⟨z,mark,inside,rad,ax⟩ := finite_meridian_development
    (actual_locus_closed pos inj G H k l) comp (polynomial_velocity_smooth_all (normalizedRadialPoly d G))
    (polynomial_velocity_smooth_all (normalizedAxialPoly d (Real.sqrt G)))
    (fun _ h => actual_log_radial_germ pos inj h)
    (fun _ h t => by simpa only [one_smul] using actual_axial_solution_germ pos inj h 1 t)
    (fun _ h => actual_state_bracket pos inj h) mem pr subset_closure
  exact ⟨z,mark,comp.of_isClosed_subset isClosed_closure (closure_mono (by rintro _ ⟨i,r,p,rfl⟩;exact inside i r p)),rad,ax⟩

end
end Ericksen.Plane.CylinderModes
