import AppendixJ.MinusComparison
import AppendixJ.MinusExtra
import AppendixJ.MinusSpeed0
import AppendixJ.MinusSpeed1

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

theorem comparison41 (c : Domain s u a) : Entry s u a 5 := by
  intro y
  change (radius s a)^2 *
    quad a (plane a (gap s u) (ratio s u) y) (condition s u 34) =
      value a (radius s a) y Minus.q41
  rw [read41 c _ rfl rfl]
  simp only [Quadratic.next,polar,speed0_eq c,speed1_eq c]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  simp only [c.m,c.p,c.h]
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q41,Quadratic.q5,Quadratic.q8,rate,speed0,speed1]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
