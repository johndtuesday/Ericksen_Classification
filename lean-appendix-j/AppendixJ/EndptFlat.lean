import AppendixJ.EndptPropagate
import AppendixJ.EndptRaw
import AppendixJ.EndptCancel44
import AppendixJ.EndptCancel51
import AppendixJ.EndptCancel56
import AppendixJ.EndptCancel113
import AppendixJ.EndptCancel178
import AppendixJ.EndptCancel179
import AppendixJ.EndptCancel190
import AppendixJ.EndptCancel192
import AppendixJ.EndptCancel212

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

/-- Constant and linear variations vanish at every angle, before specializing. -/
theorem begins (a : ℂ) (j : Fin 40) : Minus.Flat a (corrected s u a (index j)) := by
  have f := Normal.forcing spec a
  fin_cases j
  · exact ⟨(starts1 spec a).zero,(starts1 spec a).flat⟩
  · exact ⟨(starts3 spec a).zero,(starts3 spec a).flat⟩
  · exact ⟨(starts5 spec a).zero,(starts5 spec a).flat⟩
  · exact ⟨(starts6 spec a).zero,(starts6 spec a).flat⟩
  · exact ⟨(starts10 spec a).zero,(starts10 spec a).flat⟩
  · exact ⟨(starts13 spec a).zero,(starts13 spec a).flat⟩
  · exact ⟨(starts17 spec a).zero,(starts17 spec a).flat⟩
  · exact ⟨(starts21 spec a).zero,(starts21 spec a).flat⟩
  · exact starts29 spec a
  · exact ⟨(starts32 spec a).zero,(starts32 spec a).flat⟩
  · exact ⟨(starts35 spec a).zero,(starts35 spec a).flat⟩
  · exact ⟨(starts39 spec a).zero,(starts39 spec a).flat⟩
  · exact Minus.flat34 spec a
  · exact Minus.flat36 spec a
  · exact cancel44 spec a
  · exact Minus.flat40 spec a
  · exact cancel51 spec a
  · exact starts53 spec a
  · exact cancel56 spec a
  · exact ⟨(starts88 spec a).zero,(starts88 spec a).flat⟩
  · exact ⟨(starts89 spec a).zero,(starts89 spec a).flat⟩
  · exact ⟨(starts99 spec a).zero,(starts99 spec a).flat⟩
  · exact ⟨(starts109 spec a).zero,(starts109 spec a).flat⟩
  · exact ⟨(starts111 spec a).zero,(starts111 spec a).flat⟩
  · exact cancel113 spec a
  · exact ⟨(starts121 spec a).zero,(starts121 spec a).flat⟩
  · exact ⟨(starts123 spec a).zero,(starts123 spec a).flat⟩
  · exact ⟨(starts131 spec a).zero,(starts131 spec a).flat⟩
  · exact ⟨(starts143 spec a).zero,(starts143 spec a).flat⟩
  · exact starts145 spec a
  · exact ⟨(starts156 spec a).zero,(starts156 spec a).flat⟩
  · exact ⟨(starts165 spec a).zero,(starts165 spec a).flat⟩
  · exact ⟨(starts177 spec a).zero,(starts177 spec a).flat⟩
  · exact cancel178 spec a
  · exact cancel179 spec a
  · exact Minus.flat_next f (Minus.grade34 _ _) (Minus.flat34 spec a) 0
  · exact cancel190 spec a
  · exact cancel192 spec a
  · exact Minus.flat_next f (Minus.grade40 _ _) (Minus.flat40 spec a) 0
  · exact cancel212 spec a

end
end Ericksen.AppendixJ.Ends
