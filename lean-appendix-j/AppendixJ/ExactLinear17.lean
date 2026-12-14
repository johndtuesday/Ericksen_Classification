import AppendixJ.ExactDomain
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

def L17 (a _r : ℂ) (z : V) : ℂ :=
      -a*z 12

theorem readL17 (z : V) :
    varC a z (forceAt (metric s u) bx qx 17) =
      L17 a r z := by
  subst r
  rw [Normal.forcing c.spec a z 17]
  simp only [forceLin,L17]

end
end Ericksen.AppendixJ.Exact
