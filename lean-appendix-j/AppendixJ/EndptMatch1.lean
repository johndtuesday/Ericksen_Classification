import AppendixJ.EndptParameters
import AppendixJ.EndptEntry
import AppendixJ.EndptPropagate

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
set_option maxHeartbeats 39000000

open Radix
theorem comparison1 {s u : ℝ} (spec : Angle.Simple s u) : Entry s u 0 := by
  intro y
  change co (Gap.polynomial [[1]]) (height s u) u *
    quad 0 (plane (half s u) y) (Minus.source s u 1) = 1 * value (height s u) u y Ends.q1
  rw [(starts1 spec 0).value]
  obtain ⟨good,ue⟩ := parameters spec
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec,half]
  simp [co,value,Ends.q1,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    height_cast,plane,rate,speed,Minus.tail20]
  generalize Pivot.scale (s : ℂ) u = h at good ue ⊢
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
