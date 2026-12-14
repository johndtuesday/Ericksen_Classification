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

theorem step171 (s u : ℂ) :
    dilation (condition s u 30) = (4:ℂ) • condition s u 30 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem comparison171 (c : Domain s u a) : Entry s u a 13 := by
  intro y
  change (a) *
    quad a (plane a (gap s u) (ratio s u) y) (source s u 171) =
      value a (radius s a) y Minus.q171
  change _ * quad a _ (spatial (metric s u) 2 (condition s u 30)) = _
  rw [(propagate c.spec (step171 _ _) (at37 c.spec a) 2).value]
  simp only [Quadratic.next,polar,speed2_eq c]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  simp only [c.m,c.p,c.h]
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q171,qb,qa,rate,speed2]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
