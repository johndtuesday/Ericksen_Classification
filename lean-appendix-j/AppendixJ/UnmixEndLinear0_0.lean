import AppendixJ.UnmixDomain
import AppendixJ.MinusTerminal
import AppendixJ.NormalEnd
import AppendixJ.QuadTerminal

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def TL0_0 (_h _s : ℂ) (z : V) : ℂ :=
      (z 10 +
      3*z 15)

omit e in
theorem readTL0_0 (z : V) :
    varC 0 z (lastField (metric s u) bx qx tx 0 0) =
      TL0_0 h s z := by
  rw [Normal.end00 spec (Normal.forcing spec 0)]
  simp [terminalLin,tail20,TL0_0]

end
end Ericksen.AppendixJ.Unmixed
