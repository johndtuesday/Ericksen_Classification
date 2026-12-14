import AppendixJ.UnmixDomain
import AppendixJ.NormalForcing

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

def L9 (_h _s : ℂ) (z : V) : ℂ :=
      (-2*z 10 +
      z 14)

omit e in
theorem readL9 (z : V) :
    varC 0 z (forceAt (metric s u) bx qx 9) =
      L9 h s z := by
  rw [Normal.forcing spec 0 z 9]
  simp [forceLin,L9]

end
end Ericksen.AppendixJ.Unmixed
