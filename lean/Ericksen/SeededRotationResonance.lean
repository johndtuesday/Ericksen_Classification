import Ericksen.SeededRotationCylinders

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- A witnessed signed cylinder selects its actual axial principal stretch.
At nonzero pressure the two slopes have opposite signs and select it uniquely. -/
theorem witnessed_rotation_resonance {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (slope : k≠0 ∨ l≠0) (w : cylinderWitnessMark d G H k l x) :
    k≠0 ∧ k*l<0 ∧ ∃! j,-l/k=d j := by
  obtain ⟨f,s,t,_,_,_,_,_,_,_,_,push,_,ks,ls,_,⟨m⟩⟩ := w
  obtain ⟨j,ax⟩ := marked_cylinder_axial_stretch f m
  have rel : l= -(d j*k) := by rw [ax,←ks,←ls]; exact marked_cylinder_slope_identity m f.inc.1 s t push
  have nk : k≠0 := by rintro rfl; simp_all
  have ratio : -l/k=d j := by rw [rel,neg_neg,mul_div_cancel_right₀ _ nk]
  refine ⟨nk,?_,j,ratio,fun i hi => inj (hi.symm.trans ratio)⟩
  rw [rel]; nlinarith only [mul_pos (pos j) (sq_pos_of_ne_zero nk)]

/-- On a bounded complete meridian through just one measured pure-rotation
seed the pressure ratio selects a unique squared stretch under the state bound. -/
theorem seeded_rotation_pressure_resonance {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l j r₀ : ℝ} (slope : k≠0 ∨ l≠0) (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z)) (bound : DimensionBound d)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    k≠0 ∧ k*l<0 ∧ ∃! q,-l/k=d q := by
  obtain ⟨_,all⟩ := compact_seeded_rotation_cylinders pos inj slope pr z seed compact bound rad ax
  exact witnessed_rotation_resonance pos inj slope (all r₀ pr j).2

/-- Without any compatible-state dimension hypothesis, nonspectral slopes
on a compact complete measured meridian force complex dimension above two. -/
theorem nonspectral_meridian_dimension {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l j r₀ : ℝ} (slope : k≠0 ∨ l≠0) (nonspectral : ∀ q,-l/k≠d q)
    (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (compact : IsCompact (meridianStateClosure z))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    2<ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure z))) := by
  apply lt_of_not_ge
  intro dim
  obtain ⟨_,all⟩ := low_dimensional_meridian_rigidity pos inj slope pr z seed compact dim rad ax
  obtain ⟨q,eq,_⟩ := (witnessed_rotation_resonance pos inj slope (all r₀ pr j).2).2.2
  exact nonspectral q eq

end
end Ericksen.Plane.CylinderModes
