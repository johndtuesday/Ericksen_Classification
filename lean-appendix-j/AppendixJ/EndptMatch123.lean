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
/-- The second and third spatial directions act successively on the first seed. -/
theorem comparison123 {s u : ℝ} (spec : Angle.Simple s u) : Entry s u 26 := by
  intro y
  change co (Gap.polynomial [[1]]) (height s u) u *
    quad 0 (plane (half s u) y) (Minus.source s u 123) = 1 * value (height s u) u y Ends.q123
  rw [(starts123 spec 0).value]
  obtain ⟨good,ue⟩ := parameters spec
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec,half]
  simp [co,value,Ends.q123,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    height_cast,plane,rate,speed,Minus.tail20]
  generalize Pivot.scale (s : ℂ) u = h at good ue ⊢
  simp only [ue,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
