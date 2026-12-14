import AppendixJ.QuadPass
import AppendixJ.ExactDomain

/-! Polarization of the quadratic terms, before substituting the transverse velocity. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

theorem splitPolar (f g : V → ℂ) (z v : V) :
    polar (fun w => f w + g w) z v = polar f z v + polar g z v := by
  simp only [polar]
  ring

theorem pairPolar (c : ℂ) (i j : Fin 17) (z v : V) :
    polar (fun w => c*w i*w j) z v = c*(z i*v j+v i*z j) := by
  simp only [polar,Pi.add_apply]
  ring

theorem unitPolar (i j : Fin 17) (z v : V) :
    polar (fun w => w i*w j) z v = z i*v j+v i*z j := by
  simp only [polar,Pi.add_apply]
  ring

theorem negativePolar (i j : Fin 17) (z v : V) :
    polar (fun w => -w i*w j) z v = -(z i*v j+v i*z j) := by
  simp only [polar,Pi.add_apply]
  ring

theorem zeroTail (a : ℂ) (z : V) (k) : quad a z (tx k) = 0 := quad_X _ _ _

end
end Ericksen.AppendixJ.Exact
