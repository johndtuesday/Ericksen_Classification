import Ericksen.LocalPureRotationDimension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- The fixed positive simple spectrum supplies the isolated-bracket input
to both ruler orders in the pitch and translation comparisons. -/
theorem isolated_both_rulers {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    IsolatedBrackets d ∧ IsolatedBrackets (fun i => (d i)⁻¹) := by
  have iso {D : V} (p : ∀ i,0<D i) (j : Function.Injective D) : IsolatedBrackets D :=
    fixed_spectrum_isolated_brackets D ⟨(p 0).ne',(p 1).ne',(p 2).ne',sub_ne_zero.mpr (j.ne (by decide)),
      sub_ne_zero.mpr (j.ne (by decide)),sub_ne_zero.mpr (j.ne (by decide))⟩
  exact ⟨iso pos inj,iso (fun i => inv_pos.mpr (pos i)) (fun _ _ e => inj (inv_injective e))⟩

/-- At a positive simple spectrum a matched Euclidean Killing pair has
zero spin in both rulers or nonzero spin in both, even at the initial mark. -/
theorem matched_spin_zero_iff {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (push : forwardMatch f s t) : s.spin=0 ↔ t.spin=0 := by
  obtain ⟨iso,dual⟩ := isolated_both_rulers pos inj
  exact ⟨fun hs => by_contra fun ht => translation_angular_exclusion iso pos inj f s t hs ht push,
    fun ht => by_contra fun hs => angular_translation_exclusion dual pos inj f s t hs ht push⟩

/-- Nonzero spin on just one side makes both actual velocities nonzero.
This uses triviality of the joint isotropy algebra at simple spectrum. -/
theorem matched_angular_marks_move {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t) :
    s.field f.chart.base.coords≠0 ∧ t.field f.point≠0 := by
  have mem : (s.data,t.data)∈matchedKillingSpace f.chart := by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_
    simpa only [Generator.data_field] using push
  have off : s.field f.chart.base.coords≠0 := by
    intro stationary
    have eq := matched_killing_of_zero_value f pos inj mem (by simpa only [Generator.data_field] using stationary)
    exact ns (congrArg (fun p : KillingData × KillingData => p.1.1) eq)
  refine ⟨off,fun stop => ?_⟩
  have law := push.self_of_nhds
  change _=t.field f.point at law
  exact off (placed_derivative_injective _ f.chart.hasBase ((law.trans stop).trans (map_zero _).symm))

/-- When one spin is nonzero, a stationary screw axis exists on one side
exactly when it exists on the other, by the two directional pitch-floor exclusions. -/
theorem matched_angular_pure_iff {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t) :
    dot s.spin s.translation=0 ↔ dot t.spin t.translation=0 := by
  obtain ⟨iso,dual⟩ := isolated_both_rulers pos inj
  have nt := (matched_spin_zero_iff f pos inj s t push).not.mp ns
  obtain ⟨g,_,back⟩ := reciprocal_matched_frame f pos inj s t push
  constructor
  · intro pure
    obtain ⟨q,rest⟩ := pure_rotation_has_center s ns pure
    exact by_contra fun pitched => screw_pure_rotation_exclusion dual (fun i => inv_pos.mpr (pos i))
      (fun _ _ e => inj (inv_injective e)) g t s nt pitched ns rest back
  · intro pure
    obtain ⟨q,rest⟩ := pure_rotation_has_center t nt pure
    exact by_contra fun pitched => screw_pure_rotation_exclusion iso pos inj f s t ns pitched nt rest push

/-- One matched angular generator whose pitch vanishes in either ruler
supplies all the fields of a rotation mark and cylinder agreement on the
specified chart once classification is available at this spectrum. -/
theorem cylinder_of_one_pure_angular_generator {d : V}
    (classified : ∀ m : RotationMark d,Nonempty (MarkedCylinder m.frame.chart))
    (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t)
    (pure : dot s.spin s.translation=0 ∨ dot t.spin t.translation=0) : Nonempty (MarkedCylinder f.chart) := by
  have eq := matched_angular_pure_iff f pos inj s t ns push
  have ps : dot s.spin s.translation=0 := pure.elim id eq.mpr
  obtain ⟨off,moving⟩ := matched_angular_marks_move f pos inj s t ns push
  exact classified ⟨f,s,t,pos,inj,ns,(matched_spin_zero_iff f pos inj s t push).not.mp ns,
    ps,eq.mp ps,off,moving,push⟩

/-- At any marked point with even one nonzero principal twist, the only
remaining local Killing types are two translations or two genuinely pitched
screws, with the squared-pitch ratio in the fixed spectral interval. -/
theorem twisting_killing_types_of_rotation_classification {d : V}
    (classified : ∀ m : RotationMark d,Nonempty (MarkedCylinder m.frame.chart))
    (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0)
    (push : forwardMatch f s t) (twist : ∃ j,principalTwist f.axes j f.point≠0) :
    (s.spin=0 ∧ t.spin=0) ∨
    (s.spin≠0 ∧ t.spin≠0 ∧ 0<pitchSquare s ∧ 0<pitchSquare t ∧
      pitchSquare t / pitchSquare s∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d)) := by
  have both := matched_spin_zero_iff f pos inj s t push
  by_cases ns : s.spin=0
  · exact Or.inl ⟨ns,both.mp ns⟩
  have nt := both.not.mp ns
  have nc : ¬Nonempty (MarkedCylinder f.chart) := by
    rintro ⟨m⟩
    obtain ⟨j,hj⟩ := twist
    exact hj (listed_logCylinder_twists_at_mark f inj m.listed j)
  have pitch : ¬(dot s.spin s.translation=0 ∨ dot t.spin t.translation=0) :=
    fun pure => nc (cylinder_of_one_pure_angular_generator classified f pos inj s t ns push pure)
  have pp (u : Generator 0) (nz : u.spin≠0) (hp : dot u.spin u.translation≠0) : 0<pitchSquare u :=
    div_pos (sq_pos_of_ne_zero hp) (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun eq => nz (dotProduct_self_eq_zero.mp eq.symm)))
  obtain ⟨iso,dual⟩ := isolated_both_rulers pos inj
  have lo := pp s ns (fun e => pitch (Or.inl e))
  exact Or.inr ⟨ns,nt,lo,pp t nt (fun e => pitch (Or.inr e)),two_pitch_interval iso dual pos inj
    ((Finset.lt_inf'_iff _).mpr fun i _ => pos i)
    (fun i => ⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩) f s t ns nt lo push⟩

end
end Ericksen.Plane.CylinderModes
