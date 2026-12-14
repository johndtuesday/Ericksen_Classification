import AppendixJ.MinusRadial
import AppendixJ.PencilLinear

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (spec : Angle.Simple s u)
include spec

theorem seed213 (a : ℂ) : TraceAt s u a 213 := by
  have f := Normal.forcing spec a
  have d := coordinates spec
  change atC a (spatial (metric s u) 2 (condition s u 44)) = 0 ∧
    ∀ z, varC a z (spatial (metric s u) 2 (condition s u 44)) = _
  constructor
  · rw [(split_radial a 0 (along f 2) (grade44 _ _)).1]
    simp [rate]
  intro z
  rw [(split_radial a z (along f 2) (grade44 _ _)).2,Quadratic.shift_eq spec,
    Pencil.read_v51 d,Pencil.read_v51 d]
  simp [rate,diff,slope,Quadratic.shift,turn,bracketLin,gradientLin,weight_value,
    Pencil.v51,d.eh]
  field_simp [d.hm,d.hp]
  ring

end
end Ericksen.AppendixJ.Minus
