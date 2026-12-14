import Ericksen.KillingForceCharacter

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian

/-- A nonzero physical pressure slope selects a nonzero covector of the
material tangent space. It kills the marked velocity of every commutator
of matched Killing pairs, including when only the inverse slope is nonzero. -/
theorem marked_killing_character (c : Chart) (inc : incompressible c) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x))
    (slope : forceSlope (placed c) s c.base.coords≠0 ∨
      forceSlope (inverseCoord c) t (placed c c.base.coords)≠0) :
    ∃ L : V →L[ℝ] ℝ,L (s.field c.base.coords)≠0 ∧
      ∀ p q : KillingData × KillingData,p∈matchedKillingSpace c → q∈matchedKillingSpace c →
        L ((p.1.commutator q.1).field c.base.coords)=0 := by
  obtain ⟨P,Q,fwd,inv⟩ := metric_pressures_of_incompressible c inc
  have rg := c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)
  have ri := c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo _ c.hasBase))
  rcases slope with sf|si
  · refine ⟨forceForm (pullMetric (placed c)) c.base.coords,?_,fun p q hp hq =>
      force_annihilates_commutator rg fwd p.1 q.1 p.2 q.2 hp hq⟩
    rwa [forceForm_eval]
  · let B := forceForm (pullMetric (inverseCoord c)) (placed c c.base.coords)
    let J := fderiv ℝ (placed c) c.base.coords
    have reverse {p : KillingData × KillingData} (hp : p∈matchedKillingSpace c) :
        ∀ᶠ y in 𝓝 (placed c c.base.coords),fderiv ℝ (inverseCoord c) y (p.2.field y)=p.1.field (inverseCoord c y) := by
      have h := inverse_push_germ c p.1.generator p.2.generator (by simpa only [KillingData.generator_field] using hp)
      simpa only [KillingData.generator_field] using h
    refine ⟨B.comp J,?_,?_⟩
    · change B (J (s.field c.base.coords))≠0
      rw [show J (s.field c.base.coords)=_ from push.self_of_nhds]
      rwa [show B (t.field (placed c c.base.coords))=_ from forceForm_eval _ _ _]
    · intro p q hp hq
      have bracket : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x ((p.1.commutator q.1).field x)=
          (p.2.commutator q.2).field (placed c x) := matched_killing_commutator c hp hq
      change B (J _)=0
      rw [show J _=_ from bracket.self_of_nhds]
      exact force_annihilates_commutator ri inv p.2 q.2 p.1 q.1 (reverse hp) (reverse hq)

end
end Ericksen.Plane
