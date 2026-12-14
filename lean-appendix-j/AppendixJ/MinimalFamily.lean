import Mathlib.Topology.NoetherianSpace
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Set TopologicalSpace

/-- A smallest closed irreducible invariant family exists inside the specified
irreducible component by Noetherianity. Invariance is an arbitrary predicate;
the result imposes no assumption that intersections preserve irreducibility. -/
theorem exists_minimal_family {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (invariant : Closeds X → Prop) (component : Closeds X)
    (irr : IsIrreducible (component : Set X)) (inv : invariant component) :
    ∃ T : Closeds X, T ≤ component ∧ IsIrreducible (T : Set X) ∧ invariant T ∧
      ∀ U : Closeds X, U ≤ T → IsIrreducible (U : Set X) → invariant U → U = T := by
  let eligible : Set (Closeds X) :=
    {U | U ≤ component ∧ IsIrreducible (U : Set X) ∧ invariant U}
  obtain ⟨T, hT, minimal⟩ := wellFounded_lt.has_min eligible ⟨component, le_rfl, irr, inv⟩
  refine ⟨T, hT.1, hT.2.1, hT.2.2, ?_⟩
  intro U le hu hi
  rcases lt_or_eq_of_le le with lt | eq
  · exact False.elim (minimal U ⟨le.trans hT.1, hu, hi⟩ lt)
  · exact eq

/-- In J.1.3 the singular and rank-drop loci need not be irreducible.
It suffices that each nonempty closed invariant subfamily has an invariant
irreducible subfamily (later supplied by invariance of its components). -/
theorem closed_invariant_fills {X : Type*} [TopologicalSpace X]
    (T : Closeds X) (inv : Closeds X → Prop)
    (minimal : ∀ U : Closeds X, U ≤ T → IsIrreducible (U : Set X) → inv U → U = T)
    (refineFamily : ∀ U : Closeds X, U ≤ T → (U : Set X).Nonempty → inv U →
      ∃ V : Closeds X, V ≤ U ∧ IsIrreducible (V : Set X) ∧ inv V)
    (U : Closeds X) (le : U ≤ T) (nonempty : (U : Set X).Nonempty) (hi : inv U) : U = T := by
  obtain ⟨V, sub, irr, stable⟩ := refineFamily U le nonempty hi
  exact le_antisymm le (minimal V (sub.trans le) irr stable ▸ sub)

/-- Closed invariant rank-drop loci force a single rank everywhere on T.
The premise 'fills' is the consequence above applied to each nonempty sublevel. -/
theorem rank_constant_on_family {X : Type*} {T : Set X} (rank : X → ℕ)
    (fills : ∀ k, (T ∩ {x | rank x ≤ k}).Nonempty → T ⊆ {x | rank x ≤ k}) :
    ∀ x ∈ T, ∀ y ∈ T, rank x = rank y := by
  intro x hx y hy
  exact le_antisymm (fills (rank y) ⟨y, hy, show rank y ≤ rank y from le_rfl⟩ hx) (fills (rank x) ⟨x, hx, show rank x ≤ rank x from le_rfl⟩ hy)

end Ericksen.AppendixJ
