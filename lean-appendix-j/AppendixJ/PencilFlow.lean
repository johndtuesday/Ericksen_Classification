import AppendixJ.QuadMotion
import AppendixJ.PencilChart

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem keep2 (d : Data s u m p) {z : V} (e : Quiet z) :
    Quiet (shift s u a 2 z) := by
  constructor <;> simp [shift,turn,rate,bracketLin,gradientLin,last21 d.spec,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]

end
end Ericksen.AppendixJ.Pencil
