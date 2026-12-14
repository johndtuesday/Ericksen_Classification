import Ericksen.ExteriorRotationLimit

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility AmbientGerm

/-- Membership of a marked chart in the continued physical exterior, with
its original generator and the two measured force slopes. The column signs
of the witness frame are arbitrary. -/
def ExteriorWitness {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (u : Domain r) (h : BasedFrame d) : Prop :=
  h.point=meridianMark m u ∧ forwardMatch h s t ∧
    forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
    forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
    S u∈graph (inverseCoord h.chart) univ

/-- One bound for all sufficiently far source radii on this continued target
section, uniform in axial mark and in the signs of its physical frames.
The squared speed identity measures the source radius without choosing an
origin along the screw axis. -/
def ExteriorTailBound {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) : Prop :=
  ∃ M R : ℝ,0≤M ∧ ∀ (u : Domain r) (h : BasedFrame d) (δ : ℝ),ExteriorWitness g s t m S u h →
    R<δ → 0<δ → speedSq s h.chart.base.coords=pitchSquare s+dot s.spin s.spin*δ^2 →
    δ*‖brackets h.state‖≤M

/-- A sequence in one continued section that simultaneously escapes in
source radius and in the radius-normalized physical bracket norm. -/
def ExteriorBracketBlowup {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) : Prop :=
  ∃ (u : ℕ → Domain r) (h : ℕ → BasedFrame d) (δ : ℕ → ℝ),
    (∀ n,ExteriorWitness g s t m S (u n) (h n) ∧ 0<δ n ∧
      speedSq s (h n).chart.base.coords=pitchSquare s+dot s.spin s.spin*(δ n)^2) ∧
    Tendsto δ atTop atTop ∧ Tendsto (fun n=>δ n*‖brackets (h n).state‖) atTop atTop

/-- A single uniform bound across all axial labels and witnesses on the
tail is equivalent to exclusion of a simultaneous escaping sequence. -/
theorem tail_bound_iff_no_blowup {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) :
    ExteriorTailBound g s t m S ↔ ¬ExteriorBracketBlowup g s t m S := by
  constructor
  · rintro ⟨M,R,_,band⟩ ⟨u,h,δ,good,far,blow⟩
    obtain ⟨n,large,high⟩:=(far.eventually (eventually_gt_atTop R) |>.and
      (blow.eventually (eventually_gt_atTop M))).exists
    exact (not_lt_of_ge (band _ _ _ (good n).1 large (good n).2.1 (good n).2.2)) high
  · intro no
    by_contra bad
    unfold ExteriorTailBound at bad
    push_neg at bad
    choose u h δ rep above pos profile growth using fun n:ℕ=>bad (n:ℝ) (n:ℝ) (Nat.cast_nonneg _)
    exact no ⟨u,h,δ,fun n=>⟨rep n,pos n,profile n⟩,
      tendsto_atTop_mono (fun n=>(above n).le) tendsto_natCast_atTop_atTop,
      tendsto_atTop_mono (fun n=>(growth n).le) tendsto_natCast_atTop_atTop⟩

/-- Every exterior label has a slope-preserving witness in the actual
based inverse section. -/
theorem exterior_witness_exists {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (sec_ : ∀ u,(S u).base=u) (physical : ∀ u,PhysicallyRepresented g s t m (S u)) (u : Domain r) :
    ∃ h,ExteriorWitness g s t m S u h := by
  simpa only [PhysicallyRepresented,ExteriorWitness,sec_] using physical u

/-- From the one missing moving-circle estimate, any escaping sequence on the
continued section has a common-box smooth limit through two genuine matched
pure rotations with the original slopes. Finite initial irregularities in the
sequence do not change the common ball. -/
theorem exterior_limit_of_tail_bound {d r} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q} (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (bound : ExteriorTailBound g s t m S) :
    ∃ (c : V) (ρ : ℝ),s.rotation (s.field c)=0 ∧ 0<ρ ∧
      ∀ (u : ℕ → Domain r) (h : ℕ → BasedFrame d) (δ : ℕ → ℝ),
      (∀ n,ExteriorWitness g s t m S (u n) (h n)) → (∀ n,0<δ n) → Tendsto δ atTop atTop →
      (∀ n,orbitRadiusSq s c (h n).chart.base.coords=(δ n)^2) →
      ∃ (φ : ℕ → ℕ) (T : V → RulerData) (f : BasedFrame d) (a b : Generator 0),
        StrictMono φ ∧ RulerJetLimit d ρ (fun n=>radiusRulers (h (φ n)) (δ (φ n))) T ∧
        f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=(T 0).1 ∧ inverseCoord f.chart=inverseProjection ∘ T ∧
        f.axes=stateAxes d ∘ T ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
        a.rotation=s.rotation ∧ b.rotation=t.rotation ∧ a.spin≠0 ∧ b.spin≠0 ∧
        dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧ a.field 0≠0 ∧ b.field 0≠0 ∧
        forwardMatch f a b ∧
        forceSlope (placed f.chart) a f.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord f.chart) b f.point=forceSlope (inverseCoord g.chart) t g.point := by
  obtain ⟨M,R,hm,band⟩:=bound
  obtain ⟨c,ρ,axis,profile,pr,extract⟩:=escaping_rotation_limit iso pos inj s t ss ts hm
  refine ⟨c,ρ,axis,pr,?_⟩
  intro u h δ member pd far radial
  obtain ⟨N,hn⟩:=eventually_atTop.mp (far.eventually (eventually_gt_atTop R))
  let j:=fun n:ℕ=>n+N
  have inc : StrictMono j:=fun _ _ lt=>Nat.add_lt_add_right lt _
  have bounded (n) := band _ _ _ (member (j n)) (hn (j n) (Nat.le_add_left ..)) (pd _)
    (by rw [profile,radial])
  obtain ⟨φ,T,f,a,b,mono,rest⟩:=extract (h ∘ j) (δ ∘ j) _ _ (fun n=>pd _) (far.comp inc.tendsto_atTop)
    (fun n=>radial _) bounded (fun n=>⟨(member _).2.1,(member _).2.2.1,(member _).2.2.2.1⟩)
  exact ⟨j ∘ φ,T,f,a,b,inc.comp mono,rest⟩

end
end Ericksen.Plane.ScrewExterior
