import AppendixJ.PlusSeven

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

theorem uncut {s u a : ℂ} (p : P) :
    bind₁ (tangent s u a) (bind₁ cut p) = bind₁ (tangent s u a) p := by
  rw [bind₁_bind₁]
  refine congrArg (fun w : Fin 17 → Poly 7 => bind₁ w p) ?_
  funext i
  rw [cut]
  split_ifs with e
  · rcases e with rfl|rfl|rfl <;> rw [map_zero] <;> rfl
  exact bind₁_X_right _ _

theorem seven_ordinary (c : Chart s u a) (i : Fin 7) :
    bind₁ (tangent s u a) (raw s u a (seven i)) ∈ vars 7^2 := by
  have old := (Normal.initial c).raw_order c
  fin_cases i
  · exact old 0
  · exact old 1
  · exact old 2
  · exact old 3
  · exact old 5
  · let L := bind₁ (tangent s u a)
    let J := vars 7^2
    have r (j : Fin 7) : L (F s u a (selected j)) ∈ J := by
      rw [F,show L = bind₁ (tangent s u a) from rfl,uncut]
      exact old j
    have h : correctedAt s u a 55 ∈ vars 17^2 := order_two c (Or.inl (by simp))
    rw [two_weights (b := Pencil.b55 (gap s u) (ratio s u) a)
      (c := Pencil.c55 (gap s u) (ratio s u) a) rfl] at h
    have t := order_eval (centered _ _ _ : ∀ j, tangent s u a j ∈ vars 7) h
    rw [aeval_eq_bind₁,map_sub,map_add,map_mul,map_mul] at t
    have r₃ : L (F s u a 40) ∈ J := r 3
    have r₄ : L (F s u a 44) ∈ J := r 4
    have k := J.add_mem t (J.add_mem (J.mul_mem_left (L (C (Pencil.b55 (gap s u) (ratio s u) a))) r₃)
      (J.mul_mem_left (L (C (Pencil.c55 (gap s u) (ratio s u) a))) r₄))
    change L (F s u a 55) - _ + _ ∈ J at k
    simpa only [L,F,sub_add_cancel,uncut] using k
  · exact old 6

theorem seven_tangent (c : Domain s u a) (i : Fin 7) :
    bind₁ (tangent s u a) (raw s u a (seven i)) ∈ vars 7^2 :=
  (Family.bind (x := fun t => tangent s u t) c.tangent_family
    (raw_family s u a (seven i))).ideal _ (c.near.mono fun _ ct => seven_ordinary ct i)

theorem graph_contains {s u a : ℂ} {p : P} (h : bind₁ (tangent s u a) p ∈ vars 7^2) :
    p ∈ graphIdeal s u a := by
  let w : Fin 7 → P := X ∘ collisionSlots.free
  let J := graphIdeal s u a
  have g (i : Fin 17) : X i - bind₁ w (tangent s u a i) ∈ J :=
    (show Ideal.span (Set.range (fun i : Fin 17 => X i - bind₁ w (tangent s u a i))) ≤ J
      from le_sup_right) (Ideal.subset_span (Set.mem_range_self i))
  have e := polynomial_readings_congr J X _ g p
  have f := order_eval (fun i => show w i ∈ vars 17 from variable_mem _) h
  rw [aeval_X_left,AlgHom.id_apply,aeval_eq_bind₁] at e
  rw [aeval_eq_bind₁,bind₁_bind₁] at f
  have l : vars 17^2 ≤ J := le_sup_left
  simpa only [sub_add_cancel] using J.add_mem e (l f)

/-- The seven paper rows and the graph define exactly the same linear
conditions modulo the square of the displacement ideal. Thus none of
the free coordinates has acquired a hidden linear relation. -/
theorem seven_exact (c : Domain s u a) (loss : r s u a = -1) :
    firstOrder s u a = graphIdeal s u a := by
  refine le_antisymm (sup_le (sup_le (Ideal.span_le.mpr ?_) le_sup_left)
    (Ideal.span_le.mpr ?_)) (graph_le c loss)
  · rintro _ (rfl|rfl|rfl) <;> apply graph_contains (s := s) (u := u) (a := a) <;>
      rw [bind₁_X_right] <;> exact Ideal.zero_mem _
  · rintro _ ⟨i,rfl⟩
    exact graph_contains (seven_tangent c i)

end
end Ericksen.AppendixJ.Plus
