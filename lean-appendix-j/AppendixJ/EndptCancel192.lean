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

theorem cancel192 (a : ℂ) : Minus.Flat a (corrected s u a 192) := by
  have d := Minus.coordinates spec
  constructor
  · simp [corrected,adjust,(Minus.seed192 spec a).1,(Minus.seed7 spec a).1,(Minus.seed79 spec a).1,(Minus.lower0 spec a).1,(Minus.seed52 spec a).1]
  intro z
  rw [corrected,adjust_map]
  simp only [adjust,Nat.reduceMod,Function.comp_apply,(Minus.seed192 spec a).2,(Minus.seed7 spec a).2,(Minus.seed79 spec a).2,(Minus.lower0 spec a).2,(Minus.seed52 spec a).2,smul_eq_mul]

  simp [Minus.diff,Minus.slope,Pencil.v51,v55,d.eh]
  field_simp (config := {maxDischargeDepth := 60}) [d.hm,d.hp,d.jm]
  ring

end
end Ericksen.AppendixJ.Ends
