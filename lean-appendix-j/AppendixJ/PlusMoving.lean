import AppendixJ.PlusGraph

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ


variable {s u : ℝ} {a : ℂ} (c : Domain s u a) (loss : r s u a = -1)
include c

theorem transfer {i : Fin 214} (center : ∀ t, Chart s u t → F s u t i ∈ vars 17) :
    F s u a i ∈ ambient s u a ⊔ vars 17 * transverse := by
  simpa only [pow_one] using ((basic s u a i).limit c (d := 1)
    (fun t h => by rw [pow_one]; exact center t h)).2

theorem push :
    enlarged s u a ≤ Ideal.comap (bind₁ cut) (ambient s u a ⊔ vars 17 * transverse) := by
  refine sup_le (sup_le (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact transfer c (i := selected i) (fun _ h => pivot_center h i)
  · rintro _ (rfl|rfl|rfl) <;> simp [Ideal.mem_comap,cut]
  · intro f hf
    have h := order_eval cut_mem hf
    rw [aeval_eq_bind₁,pow_two] at h
    exact (show transverse*transverse ≤ ambient s u a ⊔ vars 17 * transverse from
      (mul_le_mul' transverse_le le_rfl).trans le_sup_right) h
  · rw [Ideal.mem_comap]
    change bind₁ cut (F s u a 55) ∈ _
    rw [F,again]
    exact transfer c (i := 55) (fun _ h => additional_center h)

include loss
/-- The graph equation with the longitudinal parameter retained.
One more free coordinate is killed by the added cut z₁₅ = 0. -/
theorem moving_graph (i : Fin 17) :
    cut i - aeval sevenFree (tangent s u a i) ∈ ambient s u a ⊔ vars 17 * transverse := by
  let p := tangent s u a i
  have k : bind₁ cut (X i - bind₁ (X ∘ collisionSlots.free) p) ∈
      ambient s u a ⊔ vars 17 * transverse :=
    push c (repaired_terms c loss (Normal.full_trace c.spec) i)
  have e : (fun j => bind₁ cut ((X ∘ collisionSlots.free) j)) = cut ∘ collisionSlots.free :=
    funext fun j => bind₁_X_right cut _
  rw [map_sub,bind₁_X_right,bind₁_bind₁,e,← aeval_eq_bind₁] at k
  have n : aeval (cut ∘ collisionSlots.free) p - aeval sevenFree p ∈ ambient s u a :=
    polynomial_readings_congr _ _ _ (match_free a (source s u)) p
  have r : ambient s u a ≤ ambient s u a ⊔ vars 17 * transverse := le_sup_left
  have t := (ambient s u a ⊔ vars 17 * transverse).add_mem k (r n)
  rw [sub_add_sub_cancel] at t
  exact t

theorem solved_seven (i : Fin 7) :
    germ (ambient s u a ⊔ (Ideal.span (Set.range sixFree) ⊔ vars 17 * transverse))
      (normal (plusSection.slots.solved i)) := by
  let j := plusSection.slots.solved i
  let R := Ideal.span (Set.range sixFree)
  let H := ambient s u a ⊔ (R ⊔ vars 17 * transverse)
  have h : ambient s u a ⊔ vars 17 * transverse ≤ H :=
    sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have r : R ≤ H := le_sup_left.trans le_sup_right
  apply unit_germ
  rw [← solved_cut]
  simpa only [sub_add_cancel] using H.add_mem (h (moving_graph c loss j))
    (r (centered_eval six_span (centered s u a j)))

end
end Ericksen.AppendixJ.Plus
