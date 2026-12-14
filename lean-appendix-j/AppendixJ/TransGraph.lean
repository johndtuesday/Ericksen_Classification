import AppendixJ.TransComparison53
import AppendixJ.TransComparison80
import AppendixJ.TransComparison113
import AppendixJ.TransComparison192
import AppendixJ.BalanceBridge

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Polar
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

variable {s u : ℝ} {a : ℂ}
local notation "F" => Fin 7 → ℂ
local notation "W" => Fin 6 → ℂ

/-- The six rows agree simultaneously in every tangent direction. -/
theorem table (c : Chart s u a) (y : F) :
    (readings c).square y = Balance.predicted (gap s u) (ratio s u) a y := by
  funext j
  fin_cases j
  · exact Balance.square32 c y
  · exact Balance.square35 c y
  · exact square53 c y
  · exact square80 c y
  · exact square113 c y
  · exact square192 c y

/-- A criterion on the actual graph for arbitrary multipliers. -/
theorem graph_iff (c : Chart s u a) (b : W) :
    sectionRow c b ∈ Section.vars 7 ^ 3 ↔
    ∀ i, pairing b (Balance.chartTable (gap s u) (ratio s u) a i) = 0 := by
  rw [test_quadratic (section_order c b),← Balance.five_iff _ _ _ c.nz]
  simp only [square_reading,table]

theorem vanishing (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (y : F) :
    pairing (proposed s u a) ((readings c).square y) = 0 := by
  rw [table]
  exact Balance.all_directions (Balance.chart_spectrum c) (Balance.domain c d) y

/-- The chosen combination starts in order at least three in all seven
free variables, before restriction to the plane or division by the conic. -/
theorem third_order (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    sectionRow c (proposed s u a) ∈ Section.vars 7 ^ 3 :=
  (graph_iff c _).mpr (Balance.column_zero (Balance.chart_spectrum c) (Balance.domain c d))

theorem weighted_plane (c : Chart s u a) (b : W) :
    readPlane a (sectionRow c b) = (readings c).total b := by
  simp only [readPlane,cubic_reading,Readings.total]

/-- This coefficient includes the quadratic displacement of the graph. -/
theorem cubic_value (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (x t : ℂ) :
    pairing (proposed s u a) ((readings c).cube x t) =
      ((readings c).total (proposed s u a)).value x t := by
  rw [← cubic_reading,readPlane_spec a (third_order c d),weighted_plane]

theorem profiles_iff :
    Balance.Profiles s u a ↔
    ∀ c : Chart s u a, ∀ j, (readings c).binary j = Balance.binary (gap s u) (ratio s u) a j := by
  refine ⟨fun e c => (e c).2,fun e c => ⟨?_,e c⟩⟩
  intro i j _ r _
  exact congrFun (table c _) r

end
end Ericksen.AppendixJ.Transverse
