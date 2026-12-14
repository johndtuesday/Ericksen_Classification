import AppendixJ.EndptLift
import AppendixJ.EndptPivot
import AppendixJ.EndptSpecial
import AppendixJ.MinusFirst

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem cancel190 (a : ℂ) : Minus.Flat a (corrected s u a 190) := by
  have d := Minus.coordinates spec
  constructor
  · simp [corrected,adjust,(raw190 spec a).1,(Minus.seed40 spec a).1,(pivot55 spec a).1]
  intro z
  rw [corrected,adjust_map]
  simp only [adjust,Nat.reduceMod,Function.comp_apply,(raw190 spec a).2,(Minus.seed40 spec a).2,(pivot55 spec a).2,smul_eq_mul]

  have ne := sub_ne_zero.mpr spec.su
  have un := sub_ne_zero.mpr spec.u1
  have t5 : move s u a z 0 5 = a * ratio s u * z 8 - z 5 := by
    simp [move,turn,bracketLin,gradientLin,rate,weight_value,ratio,gap]
    all_goals try field_simp [ne,un,spec.s0]
    all_goals ring
  have t8 : move s u a z 0 8 = a*z 5 + z 13*(gap s u+1)/(2*gap s u) - z 8 := by
    simp [move,turn,bracketLin,gradientLin,rate,weight_value,ratio,gap]
    all_goals try field_simp [ne,un,spec.s0]
  have t13 : move s u a z 0 13 = 0 := by
    simp [move,turn,bracketLin,gradientLin,rate,weight_value,ratio,gap]
  simp [Minus.diff,Minus.slope,rate,Pencil.v51,v55,d.eh,t5,t8,t13]
  field_simp (config := {maxDischargeDepth := 60}) [d.hm,d.hp,d.jm]
  ring

end
end Ericksen.AppendixJ.Ends
