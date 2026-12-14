import AppendixJ.MinusTerminal
import AppendixJ.QuadTerminal
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

/-- The three reduced spatial derivatives at the unmixed cylinder.
Only the last two components of the third one use the terminal fields. -/
def speed (s u h : ℂ) (i : Fin 3) (z : V) : V :=
  let m := 1/(h-1)
  let v := (h-1)/s
  let r := u*h/s
  match i.val with
  | 0 => ![z 0+h/2*z 13-z 8+z 9,z 1,2*h*(z 10+z 6)-z 2,z 11+z 12,
    z 4-2*(h-1)*(z 10+z 6),-z 5,z 6,-z 11-z 3-z 7,h/2*z 13-z 8,z 0+z 9,
    -z 14+z 15+h/2*z 16,z 3,-2*z 12,0,h/2*z 16-2*z 14,z 10,-z 16]
  | 1 => ![0,z 9,2*(m+1)*(z 11+z 7),z 10+z 6,0,h/2*z 13-z 8,2*m*(z 11+z 7),
    -z 10+z 14-z 6,-v*z 5,-v*z 5,-2*m*(z 11+z 7),z 15+z 6,
    -z 14+h/2*z 16,0,-v*z 12,2*m*(z 11+z 7)-v*z 12,0]
  | _ => ![z 10,z 11,0,0,(h-1)*z 13,z 12,z 13,-r*z 5,z 14,z 15,-z 13,r*z 5,-r*z 5,
    z 16,r*(z 8-h/2*z 13),Minus.tail20 m (s*m) 0 z,-2*u/s*(-2*z 8+h*z 13)]

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem gap_height : gap s u = 1/(Pivot.scale s u-1) := by
  have un := sub_ne_zero.mpr spec.u1
  unfold Pivot.scale gap
  rw [div_sub_one un,sub_sub_sub_cancel_right,one_div,inv_div]

theorem speed_eq (i : Fin 3) (z : V) :
    shift s u 0 i z = speed s u (Pivot.scale s u) i z := by
  have f := Normal.forcing spec 0
  have un := sub_ne_zero.mpr spec.u1
  have ne := sub_ne_zero.mpr spec.su
  have e : Pivot.scale s u-1 = (s-u)/(u-1) := by
    rw [Pivot.scale,div_sub_one un,sub_sub_sub_cancel_right]
  have g : 1/(Pivot.scale s u-1) = gap s u := (gap_height spec).symm
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [speed,shift,turn,bracketLin,gradientLin,rate,weight_value,end00 spec f,
      end01 spec f,end10 spec f,end11 spec f,terminalLin,Minus.end20 spec,last21 spec,g,ratio]
  all_goals try simp only [e,gap,Pivot.scale]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [un,ne,spec.s0]
  all_goals ring

end
end Ericksen.AppendixJ.Ends
