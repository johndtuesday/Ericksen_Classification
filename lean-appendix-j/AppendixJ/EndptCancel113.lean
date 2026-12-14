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

theorem cancel113 (a : ℂ) : Minus.Flat a (corrected s u a 113) := by
  have d := Minus.coordinates spec
  constructor
  · simp [corrected,adjust,(raw113 spec a).1,(Minus.seed7 spec a).1,(Minus.seed79 spec a).1,(Minus.lower0 spec a).1,(Minus.seed18 spec a).1,(Minus.seed52 spec a).1]
  intro z
  rw [corrected,adjust_map]
  simp only [adjust,Nat.reduceMod,Function.comp_apply,(raw113 spec a).2,(Minus.seed7 spec a).2,(Minus.seed79 spec a).2,(Minus.lower0 spec a).2,(Minus.seed18 spec a).2,(Minus.seed52 spec a).2,smul_eq_mul]

  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  simp [Minus.diff,Minus.slope,move,turn,terminalLin,rate,bracketLin,gradientLin,weight_value,
    Pencil.v51,v55,ratio,Pivot.scale,gap]
  field_simp (config := {maxDischargeDepth := 60}) [ne,sn,un,spec.s0,spec.u0]
  generalize eq1 : s - u = g
  generalize eq2 : u - 1 = b
  have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
  have ru : u = b + 1 := by linear_combination eq2
  try simp only [rs,ru]
  ring

end
end Ericksen.AppendixJ.Ends
