import AppendixJ.RayPair

namespace Ericksen.AppendixJ
variable {i j k A B C : ℂ} {t : ConstantBracket}

/-- If the rate spans all the characters, split on its support.
Cyclic reindexing preserves the order of the corresponding rulers. -/
theorem rate_only_shape (spec : SimpleRuler A B C)
    (h : RaySystem t i j k A B C) (p : RateOnly t i j k) : RayShape t i j k := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact rate_single_shape spec h p (by simpa using h.nz)
    by_cases hk : k = 0
    · subst k
      apply RayShape.back
      apply RayShape.back
      exact rate_single_shape (simple_turn (simple_turn spec)) h.turn.turn p.turn.turn hj
    apply RayShape.back
    exact rate_double_shape (simple_turn spec) h.turn p.turn hj hk
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k
      apply RayShape.back
      exact rate_single_shape (simple_turn spec) h.turn p.turn hi
    apply RayShape.back
    apply RayShape.back
    exact rate_double_shape (simple_turn (simple_turn spec)) h.turn.turn p.turn.turn hk hi
  by_cases hk : k = 0
  · subst k
    exact rate_double_shape spec h p hi hj
  exact .inl (rate_full_zero h p hi hj hk)

/-- Exhaustion of stationary brackets. Either a second character cuts
the derived algebra down to a line or every character is a rate multiple. -/
theorem ray_system_shape (spec : SimpleRuler A B C)
    (h : RaySystem t i j k A B C) : RayShape t i j k := by
  by_cases a : RatePair t i j k
  · by_cases b : RatePair (turnBracket t) j k i
    · by_cases c : RatePair (turnBracket (turnBracket t)) k i j
      · exact rate_only_shape spec h ⟨a,b,c⟩
      unfold RatePair at c
      push_neg at c
      obtain ⟨u,v,w,p,ne⟩ := c
      apply RayShape.back
      apply RayShape.back
      exact character_forces_shape (simple_turn (simple_turn spec)) h.turn.turn p ne
    unfold RatePair at b
    push_neg at b
    obtain ⟨u,v,w,p,ne⟩ := b
    apply RayShape.back
    exact character_forces_shape (simple_turn spec) h.turn p ne
  unfold RatePair at a
  push_neg at a
  obtain ⟨u,v,w,p,ne⟩ := a
  exact character_forces_shape spec h p ne

end Ericksen.AppendixJ
