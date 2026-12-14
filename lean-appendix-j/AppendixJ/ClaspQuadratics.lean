import AppendixJ.ClaspProofQ056
import AppendixJ.ClaspProofQ057
import AppendixJ.ClaspProofQ592
import AppendixJ.ClaspProofQ677
import AppendixJ.ClaspProofQ681
import AppendixJ.ArcsFinish

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-- The five remaining quadratic identities on the full tangent space. -/
theorem all_quadratics (i : Fin 21) (h : quadraticNeeded i) :
    second (Axial.source i) = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact second56
  · exact second57
  · exact second592
  · exact second677
  · exact second681

theorem quadratic_values (b : Place s u a) (H : Axial.PivotGraph s u a)
    (i : Fin 21) (h : outstanding i) : QuadValue H (Axial.source i) := by
  by_cases d : quadraticNeeded i
  · exact checked_quad b H _ (plane_checks i h).1 (all_quadratics i d)
  · exact known_quadratic b H i h d

end
end Ericksen.AppendixJ.Contact
