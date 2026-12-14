import AppendixJ.MinusProfile
import AppendixJ.NormalSix
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

def tail20 (m p a : ℂ) (z : V) :=
  -(-6*a^2*p*z 13+6*a*m*p*z 5+6*a*m*z 5+m*p*z 13+2*m*p*z 8-
     m*z 13+2*m*z 8-p*z 13-z 13)/(2*m*p)

variable (spec : Angle.Simple s u)
include spec

theorem end20 (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 2 0) =
      tail20 (gap s u) (ratio s u) a z := by
  have f := Normal.forcing spec a
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [lastField,terminal,trans_lin spec f,transportLin,top_lin spec f,
    turn,forceLin,gradientLin,bracketLin,weight_value,rate,tail20,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring


end
end Ericksen.AppendixJ.Minus
