import AppendixJ.MinusComparison
import AppendixJ.MinusScale
import AppendixJ.MinusPropagate
import AppendixJ.MinusSpeed0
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

theorem step105 (s u : ℂ) :
    dilation (condition s u 8) = (4:ℂ) • condition s u 8 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem comparison105 (c : Domain s u a) : Entry s u a 11 := by
  intro y
  change (a) *
    quad a (plane a (gap s u) (ratio s u) y) (source s u 105) =
      value a (radius s a) y Minus.q105
  change _ * quad a _ (spatial (metric s u) 2 (condition s u 8)) = _
  rw [(propagate c.spec (step105 _ _) (at15 c.spec a) 2).value]
  simp only [Quadratic.next,polar,speed0_eq c,speed2_eq c]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  simp only [c.m,c.p,c.h]
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q105,qb,qa,rate,speed0,speed2]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
