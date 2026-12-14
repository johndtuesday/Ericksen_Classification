import AppendixJ.JetStationary0
import AppendixJ.JetStationary1
import AppendixJ.JetStationary2
import AppendixJ.JetVariation

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
variable {s u v w : ℂ}

theorem still_jet (sp : SimpleRuler s 1 u) (null : jointNullCenter s u ![1,v,w]) :
    labelJet ![s,1,u] (centerHead v w) 0 = 0 := by
  funext i
  fin_cases i
  · exact still_jet_0 sp null
  · exact still_jet_1 sp null
  · exact still_jet_2 sp null

theorem center_coordinates (v w : ℂ) :
    heisenbergState v w = point (centerHead v w) 0 0 := by
  funext i
  fin_cases i <;> rfl

theorem center_velocities (sp : SimpleRuler s 1 u) (null : jointNullCenter s u ![1,v,w]) :
    labelJet ![s,1,u] (centerHead v w) 0 = 0 ∧
    second ![s,1,u] (centerHead v w) 0 0 = 0 :=
  ⟨still_jet sp null,second_zero (still_jet sp null)⟩

/-- This concerns precisely the 56 equations. No sufficiency claim
for the full differential ideal is needed in the tangent argument. -/
theorem center_equations (sp : SimpleRuler s 1 u) (null : jointNullCenter s u ![1,v,w])
    (i : Fin 56) : eval (heisenbergState v w) (rows ![s,1,u] i) = 0 := by
  rw [center_coordinates]
  have e : (aeval (R := ℂ) (point (centerHead v w) 0 0)).toRingHom =
      eval (point (centerHead v w) 0 0) := by ext <;> simp
  rw [← e]
  exact congrFun ((eval_rows ![s,1,u] (centerHead v w) 0 0).trans
    (tests_zero (still_jet sp null))) i

/-- The ambient Jacobian agrees entry by entry with the replay
formula before any row normalization or parity factor is removed. -/
theorem center_matrix (sp : SimpleRuler s 1 u) (null : jointNullCenter s u ![1,v,w]) :
    matrixAt ![s,1,u] (heisenbergState v w) =
      Matrix.of (fun i k => column ![s,1,u] (centerHead v w) k i) := by
  rw [center_coordinates,matrix_columns (still_jet sp null)]

end
end Ericksen.AppendixJ.Jet
