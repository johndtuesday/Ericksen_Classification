import AppendixJ.MinusComparison
import AppendixJ.MinusScale
import AppendixJ.QuadOrigin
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

theorem comparison156 (c : Domain s u a) : Entry s u a 12 := by
  intro y
  change (a*(radius s a)) *
    quad a (plane a (gap s u) (ratio s u) y) (source s u 156) =
      value a (radius s a) y Minus.q156
  rw [source,(at156 c.spec a).value,squareRow]
  simp only [Quadratic.next,polar,speed2_eq c]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  simp only [c.m,c.p,c.h]
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q156,qb,qa,rate,speed2]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
