import Ericksen.ExteriorTargetBound
import Ericksen.ExteriorRadiusComparison

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility AmbientGerm

/-- The source radius times the original bracket norm is uniformly bounded
on the physical exterior tail at fixed positive simple spectrum with isolated
brackets. The axial labels, sign lifts, pitches and slopes need no extra bound. -/
theorem physical_exterior_tail_bound {d r} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin≠0) {q} (axis : t.rotation (t.field q)=0)
    (m : PhysicalMeridian t q g.point) (hr : 0≤r) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (sec_ : ∀ u,(S u).base=u) (physical : ∀ u,PhysicallyRepresented g s t m (S u)) :
    ExteriorTailBound g s t m S := by
  obtain ⟨M,K,pm,cap⟩:=exterior_target_bound iso pos inj g s t ss ts axis m S sec_ physical
  obtain ⟨C,pc,compare⟩:=exterior_radius_comparison (r:=r) pos g s t ss ts axis m
  refine ⟨2*C*M,C*(1+max 1 K),by positivity,?_⟩
  intro u f δ member far _ profile
  have le:=compare u f δ (hr.trans_lt u.property) member.1 member.2.1 profile
  have gt : max 1 K<u.val 0:=lt_of_add_lt_add_left (lt_of_mul_lt_mul_left (far.trans_le le) pc.le)
  have hi:=cap u f member ((le_max_right ..).trans_lt gt)
  have scale : δ≤(2*C)*u.val 0:=le.trans (by
    have b:=mul_le_mul_of_nonneg_left ((le_max_left ..).trans gt.le) pc.le
    linarith only [b])
  exact (mul_le_mul_of_nonneg_right scale (norm_nonneg (brackets f.state))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi.le (by positivity))

/-- Every escaping source-radius sequence in the continued physical exterior
has a smooth common-ball subsequence with an actual matched pair of pure
rotation generators and the two original slopes. -/
theorem physical_exterior_rotation_limit {d r} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q} (m : PhysicalMeridian t q g.point) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (axis : t.rotation (t.field q)=0) (hr : 0≤r)
    (sec_ : ∀ u,(S u).base=u) (physical : ∀ u,PhysicallyRepresented g s t m (S u)) :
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
  exact exterior_limit_of_tail_bound iso pos inj g s t ss ts m S
    (physical_exterior_tail_bound iso pos inj g s t ss ts axis m hr S sec_ physical)

end
end Ericksen.Plane.ScrewExterior
