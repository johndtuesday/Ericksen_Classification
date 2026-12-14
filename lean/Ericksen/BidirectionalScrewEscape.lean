import Ericksen.EscapingSourceRadii

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior AmbientGerm

/-- A cap on the target radius gives the uniform source-radius threshold
C(1+b) on the same section, for every axial label and every physical witness.
The threshold uses the exact nonnegative material radius, even on its axis. -/
theorem source_radius_from_target_cap {d : V} {r : ℝ} (hr : 0≤r) (g : BasedFrame d)
    (pos : ∀ i,0<d i) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q c : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q g.point) :
    ∃ C : ℝ,0<C ∧ ∀ b : ℝ,∀ (u : Domain r) (h : BasedFrame d),
      h.point=meridianMark m u → forwardMatch h s t → u.val 0≤b →
      Real.sqrt (orbitRadiusSq s c h.chart.base.coords)≤C*(1+b) := by
  obtain ⟨C,pc,estimate⟩ := exterior_radius_comparison (r:=r) pos g s t ss ts qa m
  refine ⟨C,pc,fun b u h pt matched capped => ?_⟩
  have sq : 0≤orbitRadiusSq s c h.chart.base.coords := by
    unfold orbitRadiusSq dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have own := estimate u h _ (hr.trans_lt u.property) pt matched
    (by rw [Real.sq_sqrt sq,axis_speed_profile s ss ca])
  exact own.trans (mul_le_mul_of_nonneg_left (add_le_add_left capped 1) pc.le)

/-- Divergence of either physical radius is equivalent to divergence of
the other along arbitrary represented labels in one positive-radius
meridian, with no restrictions on the axial coordinates. -/
theorem physical_radii_escape_iff {d : V} {r : ℝ} (hr : 0≤r) (g : BasedFrame d)
    (pos : ∀ i,0<d i) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q c : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q g.point) (u : ℕ → Domain r) (h : ℕ → BasedFrame d)
    (points : ∀ n,(h n).point=meridianMark m (u n)) (matched : ∀ n,forwardMatch (h n) s t) :
    Tendsto (fun n => (u n).val 0) atTop atTop ↔
      Tendsto (fun n => Real.sqrt (orbitRadiusSq s c (h n).chart.base.coords)) atTop atTop := by
  refine ⟨fun H => (escaping_source_radii pos s t ss ts qa ca m u h points matched H).1,?_⟩
  intro far
  obtain ⟨C,_,cap⟩ := source_radius_from_target_cap hr g pos s t ss ts qa ca m
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [far.eventually (eventually_gt_atTop (C*(1+b)))] with n above
  exact le_of_lt (lt_of_not_ge fun small => (not_lt_of_ge (cap b _ _ (points n) (matched n) small)) above)

/-- Every bounded source-radius subfamily has bounded target radii,
uniformly in all target labels and all physical representatives. -/
theorem target_radius_from_source_cap {d : V} {r : ℝ} (g : BasedFrame d)
    (pos : ∀ i,0<d i) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q c : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q g.point) (b : ℝ) :
    ∃ B : ℝ,∀ (u : Domain r) (h : BasedFrame d),h.point=meridianMark m u → forwardMatch h s t →
      Real.sqrt (orbitRadiusSq s c h.chart.base.coords)≤b → u.val 0≤B := by
  classical
  by_contra! no
  choose u h point push small above using fun n : ℕ => no (n : ℝ)
  have far := tendsto_atTop_mono (fun n => (above n).le) tendsto_natCast_atTop_atTop
  have high := (escaping_source_radii pos s t ss ts qa ca m u h point push far).1.eventually (eventually_gt_atTop b)
  obtain ⟨n,hn⟩ := high.exists
  exact (not_lt_of_ge (small n)) hn

/-- An eventual assertion for all representatives on a fixed physical section
has exactly the same meaning at large target radius and at large measured
source radius. The witness-dependent assertion can include any jet order. -/
theorem uniform_screw_tail_iff {d : V} {r : ℝ} (hr : 0≤r) (g : BasedFrame d)
    (pos : ∀ i,0<d i) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q c : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (Q : Domain r → BasedFrame d → Prop) :
    (∃ B : ℝ,∀ u h,ExteriorWitness g s t m S u h → B<u.val 0 → Q u h) ↔
    (∃ b : ℝ,∀ u h,ExteriorWitness g s t m S u h → b<Real.sqrt (orbitRadiusSq s c h.chart.base.coords) → Q u h) := by
  constructor
  · rintro ⟨B,law⟩
    obtain ⟨C,_,cap⟩ := source_radius_from_target_cap hr g pos s t ss ts qa ca m
    refine ⟨C*(1+B),fun u h witness far => law u h witness ?_⟩
    exact lt_of_not_ge fun small => (not_lt_of_ge (cap B u h witness.1 witness.2.1 small)) far
  · rintro ⟨b,law⟩
    obtain ⟨B,cap⟩ := target_radius_from_source_cap (r:=r) g pos s t ss ts qa ca m b
    refine ⟨B,fun u h witness far => law u h witness ?_⟩
    exact lt_of_not_ge fun small => (not_lt_of_ge (cap u h witness.1 witness.2.1 small)) far

end
end Ericksen.Plane.CylinderModes
