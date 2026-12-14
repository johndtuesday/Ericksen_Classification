import AppendixJ.NormalForce0
import AppendixJ.NormalForce1
import AppendixJ.NormalForce2
import AppendixJ.NormalGradient

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

theorem forcing {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) : Force s u a := by
  intro z k
  fin_cases k
  · exact force_lin0 spec a z 0
  · exact force_lin0 spec a z 1
  · exact force_lin0 spec a z 2
  · exact force_lin0 spec a z 3
  · exact force_lin0 spec a z 4
  · exact force_lin0 spec a z 5
  · exact force_lin0 spec a z 6
  · exact force_lin0 spec a z 7
  · exact force_lin0 spec a z 8
  · exact force_lin1 spec a z 0
  · exact force_lin1 spec a z 1
  · exact force_lin1 spec a z 2
  · exact force_lin1 spec a z 3
  · exact force_lin1 spec a z 4
  · exact force_lin1 spec a z 5
  · exact force_lin1 spec a z 6
  · exact force_lin1 spec a z 7
  · exact force_lin1 spec a z 8
  · exact force_lin2 spec a z 0
  · exact force_lin2 spec a z 1
  · exact force_lin2 spec a z 2
  · exact force_lin2 spec a z 3
  · exact force_lin2 spec a z 4
  · exact force_lin2 spec a z 5
  · exact force_lin2 spec a z 6
  · exact force_lin2 spec a z 7
  · exact force_lin2 spec a z 8

end
end Ericksen.AppendixJ.Normal
