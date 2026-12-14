import AppendixJ.SectionLayouts
import AppendixJ.JetRemainder

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

variable {s n : ℕ} {B : Type*} [CommRing B]

/-- Linear measurement on the displacements from the moving cylinder. -/
def measurement (c : NormalCut) (z : Fin 17 → B) : B :=
  z c.left - (c.sign : B) * z c.right

theorem measured_slot_mem (H : Ideal B) (z : Fin 17 → B) (c : NormalCut)
    (cut : measurement c z = 0) (source : z c.right ∈ H) : z c.left ∈ H := by
  rw [sub_eq_zero.mp cut]
  exact H.mul_mem_left _ source

/-- In the cut ring the solved rows need only hold to first order.
The two measurements and the partition then let Nakayama recover the
full normal ideal, including the slots removed by the cuts. -/
theorem section_free_generate [IsLocalRing B] [IsNoetherianRing B]
    (p : SlotPartition s n) (z : Fin 17 → B) (track : z 0 = 0) (scale : z 1 = 0)
    (first : measurement p.first z = 0) (second : measurement p.second z = 0)
    (M : Matrix (Fin s) (Fin s) B) (unit : IsUnit M.det)
    (linear : ∀ i, M.mulVec (z ∘ p.solved) i ∈
      Ideal.span (Set.range (z ∘ p.free)) ⊔ maximalIdeal B * Ideal.span (Set.range z)) :
    Ideal.span (Set.range (z ∘ p.free)) = Ideal.span (Set.range z) := by
  let J := Ideal.span (Set.range z)
  let W := Ideal.span (Set.range (z ∘ p.free))
  let H := W ⊔ maximalIdeal B * J
  have free (j : Fin n) : z (p.free j) ∈ H :=
    (show W ≤ H from le_sup_left) (Ideal.subset_span ⟨j,rfl⟩)
  have source (i : Fin 17) (h : i = 0 ∨ ∃ j, i = p.free j) : z i ∈ H := by
    rcases h with rfl | ⟨j,rfl⟩
    · rw [track]; exact H.zero_mem
    · exact free j
  have solved := pivot_readings_mem H M unit _ linear
  apply le_antisymm (Ideal.span_mono (Set.range_comp_subset_range _ _))
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B) (IsNoetherian.noetherian _)
    (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change z i ∈ H
  rcases p.cover i with rfl | rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [track]; exact H.zero_mem
  · rw [scale]; exact H.zero_mem
  · exact measured_slot_mem H z _ first (source _ p.firstSource)
  · exact measured_slot_mem H z _ second (source _ p.secondSource)
  · exact solved j
  · exact free j

variable [Algebra ℂ B]

/-- Inputs at a section. The central ideal membership and the estimate on
the varying rows are distinct obligations. A central witness alone does
not give the estimate in m J². -/
def SectionRows (c : NormalSection s n) (z : Fin 17 → B) (m : Ideal B) : Prop :=
  let J := Ideal.span (Set.range z)
  let y := z ∘ c.slots.free
  (∃ M : Matrix (Fin s) (Fin s) B, IsUnit M.det ∧
    ∀ i, M.mulVec (z ∘ c.slots.solved) i ∈ Ideal.span (Set.range y) ⊔ m * J) ∧
  ∃ Q : Set (MvPolynomial (Fin n) ℂ), PowerWitness Q c.readings c.powers ∧
    ∀ p ∈ Q, p.IsHomogeneous 2 ∧ aeval y p ∈ m * J^2

/-- Construct the joint row estimates from equations on a corrected pivot
graph. The same graph is used for the entire set of quadratic equations.
No restriction on the moving angle is imposed by the two cuts. -/
theorem section_rows_of_graph (c : NormalSection s n) (z : Fin 17 → B) (m : Ideal B)
    (centered : Ideal.span (Set.range z) ≤ m)
    (M : Matrix (Fin s) (Fin s) B) (unit : IsUnit M.det) (graph : Fin s → B)
    (graphMem : ∀ i, graph i ∈ Ideal.span (Set.range (z ∘ c.slots.free)))
    (error : ∀ i, M.mulVec ((z ∘ c.slots.solved) - graph) i ∈ Ideal.span (Set.range z)^3)
    (Q : Set (MvPolynomial (Fin n) ℂ)) (powers : PowerWitness Q c.readings c.powers)
    (jets : ∀ q ∈ Q, q.IsHomogeneous 2 ∧
      ∃ (p : MvPolynomial (Fin s ⊕ Fin n) B) (P : MvPolynomial (Fin n) B),
        aeval (Sum.elim (z ∘ c.slots.solved) (z ∘ c.slots.free)) p = 0 ∧
        eval (z ∘ c.slots.free) P = aeval (Sum.elim graph (z ∘ c.slots.free)) p ∧
        P - MvPolynomial.map (algebraMap ℂ B) q ∈ jetError m n 2) :
    SectionRows c z m := by
  let J := Ideal.span (Set.range z)
  have small : J^3 ≤ m * J := by
    rw [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_two]
    exact mul_le_mul' (Ideal.mul_le_left.trans centered) le_rfl
  have close := pivot_readings_mem (J^3) M unit _ error
  refine ⟨⟨1, by simp, ?_⟩, Q, powers, ?_⟩
  · intro i
    rw [Matrix.one_mulVec]
    have diff : (z ∘ c.slots.solved) i - graph i ∈ m * J := small (close i)
    exact Submodule.mem_sup.mpr ⟨graph i, graphMem i, _, diff, by simp⟩
  · intro q hq
    obtain ⟨hom,p,P,zero,subst,correction⟩ := jets q hq
    refine ⟨hom, quadratic_row_from_jet (z ∘ c.slots.free) J (fun i =>
      Ideal.subset_span (Set.mem_range_self (c.slots.free i))) centered P q ?_ correction⟩
    rw [subst]
    exact necessary_row_on_pivot_graph J M unit _ graph _ error p zero

/-- On every listed section the ordered power memberships force nilpotence
of all normal displacements, even in a nonreduced cut algebra. -/
theorem section_transverse_nilpotent [IsLocalRing B] [IsNoetherianRing B]
    (c : NormalSection s n) (z : Fin 17 → B)
    (track : z 0 = 0) (scale : z 1 = 0)
    (first : measurement c.slots.first z = 0) (second : measurement c.slots.second z = 0)
    (rows : SectionRows c z (maximalIdeal B)) :
    IsNilpotent (Ideal.span (Set.range z)) := by
  obtain ⟨⟨M,unit,linear⟩,Q,powers,jets⟩ := rows
  have gen := section_free_generate c.slots z track scale first second M unit linear
  apply normal_nilpotent_of_homogeneous_rows _ _ gen Q
  · exact fun p hp => ⟨2, jets p hp⟩
  · exact fun v hv => c.separate v (readings_vanish powers v hv)

end Ericksen.AppendixJ
