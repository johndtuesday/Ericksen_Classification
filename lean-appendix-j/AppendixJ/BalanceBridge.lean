import AppendixJ.BalanceCoframe
import AppendixJ.BalanceDomain

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open Pivot
variable {s u : ℝ} {a : ℂ}

/-- Outstanding comparisons with the original six equations. The first
two quadratic profiles are obtained directly from the equations below.
All six cubic readings include the second displacement of the graph. -/
def Profiles (s u : ℝ) (a : ℂ) : Prop :=
  ∀ c : Chart s u a,
    (∀ i j, i ≤ j → ∀ r : Fin 6, 2 ≤ r →
      (Polar.readings c).square (Polar.probe i j) r =
        predicted (gap s u) (ratio s u) a (Polar.probe i j) r) ∧
    (∀ r, (Polar.readings c).binary r = binary (gap s u) (ratio s u) a r)

theorem square_table (c : Chart s u a) (data : Profiles s u a)
    (i j : Fin 7) (hij : i ≤ j) :
    (Polar.readings c).square (Polar.probe i j) =
      predicted (gap s u) (ratio s u) a (Polar.probe i j) := by
  funext r
  by_cases h : 2 ≤ r
  · exact (data c).1 i j hij r h
  have e : r = 0 ∨ r = 1 := by omega
  rcases e with e|e
  · subst r; exact square32 c _
  · subst r; exact square35 c _

theorem pairings (d : (Angle.D s u).eval (a^2) ≠ 0) (data : Profiles s u a) :
    Polar.Pairings s u a := by
  intro c
  refine ⟨?_,cubic (chart_spectrum c) (domain c d) (Polar.readings c) (data c).2⟩
  intro i j hij
  rw [square_table c data i j hij]
  exact all_directions (chart_spectrum c) (domain c d) _

end
end Ericksen.AppendixJ.Balance
