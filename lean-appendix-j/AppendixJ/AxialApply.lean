import AppendixJ.AxialTable

/-! Each use of a multiplied row is justified from the same source.
The tests of the two axes can use all seven free-coordinate multipliers. -/
namespace Ericksen.AppendixJ.Axial
open Section Radix
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000

def region (b : Bool) : Region := if b then plane else onAxes

variable {a : ℂ} {J : Ideal Q}

theorem use_column (ha : a ≠ 0) (b : Bool) {i : Fin 21} {j : Option (Fin 7)}
    (hr : Realized J a (source i)) (ok : allowed b (i,j) = true) :
    Matches J a (region b) (column (i,j)) := by
  cases j with
  | none =>
    cases b with
    | true => simp [allowed] at ok
    | false => exact plain hr (by simpa [allowed] using ok)
  | some j =>
    refine multiplied ha hr (small i) j ?_
    intro x t ht
    cases b with
    | false => exact Or.inl ht
    | true => exact Or.inr (by simpa [allowed] using ok)

theorem use_packet (ha : a ≠ 0) {b : Bool} {w : Recipe}
    (ok : (w.all fun z => allowed b z.2) = true)
    (hr : ∀ i, Realized J a (source i)) :
    ∀ z ∈ packet w, Matches J a (region b) z.2 := by
  intro z h
  obtain ⟨⟨k,i,j⟩,mem,rfl⟩ := List.mem_map.mp h
  exact use_column ha b (hr i) (j := j) (List.all_eq_true.mp ok _ mem)

/-- Just four ambient rows are used in the first calculation. -/
def core (i : Fin 21) : Prop := i = 0 ∨ i = 9 ∨ i = 13 ∨ i = 17
instance (i : Fin 21) : Decidable (core i) := by unfold core; infer_instance

theorem core_indices (i : Fin 21) : core i ↔
    (source i).index = 3 ∨ (source i).index = 80 ∨ (source i).index = 156 ∨
    (source i).index = 298 := by
  fin_cases i <;> decide +kernel

end
end Ericksen.AppendixJ.Axial
