import Ericksen.PairedTranslationTwist

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The fully twisting alternative excludes two translations on the original
chart. A nontrivial matched generator on the source suffices. -/
theorem zero_spin_match_loses_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (zero : s.spin=0) (nontrivial : s.translation≠0) (push : forwardMatch f s t) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  have tz := (matched_spin_zero_iff f pos inj s t push).mp zero
  have value (g : Generator 0) (z : g.spin=0) (x : V) : g.field x=g.translation := by
    rw [←g.data_field]; simp [Generator.data,KillingData.field,z]
  have tr : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x s.translation=t.translation := by
    simpa only [forwardMatch,value s zero,value t tz] using push
  have nv : t.translation≠0 := by
    intro e
    have back := ((forward_inverse_translation f.chart _ _).mp tr).self_of_nhds
    rw [e,map_zero] at back
    exact nontrivial back.symm
  exact paired_translations_zero_twist f inj s.translation t.translation nontrivial nv tr

/-- Every fully twisting nontrivial matched Killing germ has two genuinely
pitched screws. Both pitch squares are positive and their ratio lies in the
closed spectral interval. There is no extra calibration hypothesis here. -/
theorem fully_twisting_requires_two_pitches {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0)
    (push : forwardMatch f s t) (all : ∀ i,principalTwist f.axes i f.point≠0) :
    s.spin≠0 ∧ t.spin≠0 ∧ 0<pitchSquare s ∧ 0<pitchSquare t ∧
    pitchSquare t / pitchSquare s∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d) := by
  rcases bounded_twisting_killing_types f pos inj bound s t push ⟨0,all 0⟩ with tr|pitched
  · obtain ⟨i,zero⟩ := zero_spin_match_loses_twist f pos inj s t tr.1 (nz.resolve_left (not_not.mpr tr.1)) push
    exact (all i zero).elim
  · exact pitched

/-- Under the one remaining core calibration, no nontrivial matched
Euclidean Killing germ at a positive simple spectrum satisfying the
dimension bound can have all three spatial principal twists nonzero. -/
theorem killing_exclusion_of_core (calibrated : constructScrewCoreCalibration)
    {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0)
    (push : forwardMatch f s t) : ∃ i,principalTwist f.axes i f.point=0 := by
  by_cases z : s.spin=0
  · exact zero_spin_match_loses_twist f pos inj s t z (nz.resolve_left (not_not.mpr z)) push
  · exact ⟨0,(angular_classification_of_core calibrated f pos inj bound s t z push).2.self_of_nhds 0⟩

end
end Ericksen.Plane.CylinderModes
