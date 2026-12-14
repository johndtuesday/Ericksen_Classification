import AppendixJ.MinusComparison
import AppendixJ.MinusScale
import AppendixJ.MinusPropagate
import AppendixJ.MinusSpeed2

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

theorem comparison37 (c : Domain s u a) : Entry s u a 4 := by
  intro y
  change (a) *
    quad a (plane a (gap s u) (ratio s u) y) (source s u 37) =
      value a (radius s a) y Minus.q37
  change _ * quad a _ (condition s u 30) = _
  rw [(at37 c.spec a).value]
  simp only [Quadratic.next,polar,speed2_eq c]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  simp only [c.m,c.p,c.h]
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q37,qb,qa,rate,speed2]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
