import AppendixJ.RayHalfTrace
import AppendixJ.RayCoordinate

namespace Ericksen.AppendixJ

variable {a b c d e f i j k A B C : ℂ}

theorem line_last_zero (spec : SimpleRuler A B C)
    (h : LineRows a b 0 d e f i j k A B C) (supp : a ≠ 0 ∨ b ≠ 0) :
    RayShape (lineRay a b 0 d e f i j k) i j k := by
  by_cases ha : a = 0
  · subst a
    apply RayShape.back
    apply RayShape.back
    exact axial_line_shape (simple_turn (simple_turn spec)) (supp.resolve_left (not_not.mpr rfl)) h.turn.turn
  by_cases hb : b = 0
  · subst b
    apply RayShape.back
    exact axial_line_shape (simple_turn spec) ha h.turn
  exact two_entry_shape spec ha hb h

/-- A commutator line cannot have full support. The two possible
smaller supports give exactly the three axial alternatives or zero. -/
theorem line_ray_shape (spec : SimpleRuler A B C)
    (h : LineRows a b c d e f i j k A B C) (supp : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    RayShape (lineRay a b c d e f i j k) i j k := by
  rcases line_missing_index h with rfl|rfl|rfl
  · apply RayShape.back
    exact line_last_zero (simple_turn spec) h.turn (by tauto)
  · apply RayShape.back
    apply RayShape.back
    exact line_last_zero (simple_turn (simple_turn spec)) h.turn.turn (by tauto)
  exact line_last_zero spec h (by tauto)

theorem character_forces_shape {t : ConstantBracket} {u v w : ℂ}
    (spec : SimpleRuler A B C) (h : RaySystem t i j k A B C)
    (p : RayCharacter t i j k u v w) (ne : i*v ≠ j*u) :
    RayShape t i j k := by
  obtain ⟨a,b,d,e,f,rfl⟩ := character_line h.rate p ne
  exact line_ray_shape spec (line_pressure_rows h) (.inr (.inr one_ne_zero))

end Ericksen.AppendixJ
