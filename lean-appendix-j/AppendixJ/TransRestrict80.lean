import AppendixJ.TransDerivative80
import AppendixJ.QuadMatch
import AppendixJ.TransSlice80

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem restrict80 (d : Pencil.Data s u m p) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    quad a (direction s u a y) (firstList (metric s u) 80) = slice80 m p a y := by
  change quad a (direction s u a y) (spatial (metric s u) 1 (condition s u 0)) = _
  rw [read_q80 d]
  rw [show direction s u a y = displacement m p a y by rw [direction,d.em,d.eh,d.ep]; rfl]
  exact evaluate80 d.hm d.hp ha hr y

end
end Ericksen.AppendixJ.Transverse
