import Ericksen.PhysicalCylinderCurrentModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- A scalar shear satisfying the radial square identity and vanishing on all axial derivatives passes the three component tests. -/
theorem shear_square_channel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E)
    (L : E →L[ℝ] ℝ) (sq : ∀ u,L (A (A u))=L u) (ax : ∀ u,L (B u)=0) :
    (∀ u,L (B (B u))=0) ∧ (∀ u,L (radialCubicResidual A u)=0) ∧ ∀ u,L (B (A u))= -L (B u) := by
  refine ⟨fun _=>ax _,?_,fun u=>by rw [ax,ax,neg_zero]⟩
  intro u;simp only [radialCubicResidual,map_sub,map_add,map_smul,smul_eq_mul];rw [sq (A u),sq u];ring

/-- The measured in-plane shear at radial weight minus two passes its three tests once its second axial derivative vanishes. -/
theorem fast_shear_channel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E)
    (br : ∀ u,B (A u)-A (B u)=B u) (L : E →L[ℝ] ℝ) (fast : ∀ u,L (A u)= -2*L u)
    (two : ∀ u,L (B (B u))=0) :
    (∀ u,L (B (B u))=0) ∧ (∀ u,L (radialCubicResidual A u)=0) ∧ ∀ u,L (B (A u))= -L (B u) := by
  refine ⟨two,?_,?_⟩
  · intro u;simp only [radialCubicResidual,map_sub,map_add,map_smul,smul_eq_mul];rw [fast (A (A u)),fast (A u),fast u];ring
  · intro u;have z := congrArg L (br u);change L (_-_)=_ at z;rw [map_sub,fast] at z;linarith

/-- All stationary cylinder channels pass on the full ideal tangent, including the diagonal zero-slope cylinder and arbitrary independent variations of both pitches. -/
theorem calibrated_cylinder_channels : cylinderChannelTest := by
  intro d pos inj bound G H k l v w cal o zf rf A B h i j ij L
  obtain ⟨n,_,jet⟩ := cal
  have mem := witnessedMark_actual w
  have block := (witnessed_cylinder_pressure_data pos inj w).1
  have laws := stationary_cylinder_current_modes pos inj mem n jet block rf zf
  have press := pitched_shear_modes pos inj mem n jet block rf zf
  have br : ∀ u,B (A u)-A (B u)=B u := pitched_operator_bracket pos inj G H k l o rf zf
  rcases ij with q|q|q
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    have e := shear_square_channel A B L (fun u=>(laws u).2.2.2.2.1) (fun u=>(laws u).1)
    exact ⟨e.1,fun _=>e.2⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    have e := shear_square_channel A B L (fun u=>(laws u).2.2.2.2.2) (fun u=>(laws u).2.1)
    exact ⟨e.1,fun _=>e.2⟩
  · by_cases hz : h=0
    · rw [if_pos hz] at q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      have e := fast_shear_channel A B br L (fun u=>(press u).1) (fun u=>(laws u).2.2.2.1)
      exact ⟨e.1,fun _=>e.2⟩
    · rw [if_neg hz] at q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact ⟨fun u=>(laws u).2.2.1,fun ne=>(ne rfl).elim⟩

/-- The full stationary third-jet test from the signed-cylinder release follows from equilibrium and Euclidean compatibility. -/
theorem stationary_cylinder_jet : stationaryCylinderJetTest :=
  cylinder_channels_iff_jet.mp calibrated_cylinder_channels

/-- Under the fixed-spectrum dimension bound a nonzero angular material generator gives a marked cylinder and all spatial principal twists vanish on a neighborhood of the original spatial mark. Both pitches are allowed. -/
theorem marked_angular_killing_classification {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 :=
  angular_classification_of_stationary_jet_test stationary_cylinder_jet f pos inj bound s t ss push

/-- Appendix H's local Euclidean exclusion: one nonzero matched material Killing generator forces a spatial principal twist to vanish at the original marked germ. -/
theorem marked_euclidean_killing_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0) (push : forwardMatch f s t) :
    ∃ i,principalTwist f.axes i f.point=0 :=
  killing_exclusion_of_stationary_jet_test stationary_cylinder_jet f pos inj bound s t nz push
end
end Ericksen.Plane.CylinderModes
