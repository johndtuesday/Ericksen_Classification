import AppendixJ.EndptGraph
import AppendixJ.EndptLift
import AppendixJ.EndptGates

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

open Radix
def half (s u : ℂ) := Pivot.scale s u / 2

/-- One identity on the ten free coordinates. The denominator on the left
merely clears the row. Only the factor on the right needs to be a unit. -/
def Entry (s u : ℝ) (j : Fin 40) :=
  ∀ y : V, co (denominator j) (height s u) u *
    quad 0 (plane (half s u) y) (corrected s u 0 (index j)) =
    factor (gap s u) (ratio s u) (index j) * value (height s u) u y (numerator j)

def Comparison (s u : ℝ) := ∀ j, Entry s u j

theorem height_cast (s u : ℝ) : (↑(height s u) : ℂ) = Pivot.scale s u := by
  simp [height,Pivot.scale]

end
end Ericksen.AppendixJ.Ends
