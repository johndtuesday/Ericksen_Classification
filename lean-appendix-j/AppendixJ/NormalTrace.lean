import AppendixJ.NormalSix
import AppendixJ.NormalTaylor
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℝ} {a : ℂ}

theorem unmask (s u a : ℂ) (z : V) (i : Fin 7) :
    profile a (gap s u) (Pivot.scale s u) (ratio s u) u (mask z) i =
    profile a (gap s u) (Pivot.scale s u) (ratio s u) u z i := by
  fin_cases i <;> rfl

/-- All six comparisons left after the first curl equation. -/
theorem remaining (spec : Angle.Simple s u) : Remaining s u a := by
  have f := forcing spec a
  intro i hi
  apply compare a (p := firstList (metric s u) (selected i)) (selected_base f i hi)
  intro z
  rw [selected_lin spec f (mask z) i hi (by rfl),unmask,profile_map]
  have e : (eval z) ∘ (X : Fin 17 → P) = z := by ext; simp
  rw [e]
  simp only [eval_C]

theorem full_trace (spec : Angle.Simple s u) : Trace s u a :=
  complete_trace spec (remaining spec)

/-- In particular, no Taylor comparisons or rank hypotheses are needed
to construct the seven-variable tangent graph on the ordinary chart. -/
theorem solved (c : Chart s u a) {K : Ideal P} (inc : pivotIdeal s u a ≤ K) :
    ∃ G : Reduction K collisionSlots.free, G.tangent = tangent s u a :=
  reduction c (full_trace c.spec) inc

theorem ordinary (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2)) :
    ∃ G : Reduction (shortSystem s u a) collisionSlots.free, G.tangent = tangent s u a :=
  solved (chart_of_regular spec reg) (pivot_le s u a)

end
end Ericksen.AppendixJ.Normal
