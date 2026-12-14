import AppendixJ.ExactMatch43
import AppendixJ.ExactMatch47
import AppendixJ.ExactMatch49
import AppendixJ.ExactMatch56
import AppendixJ.ExactMatch79
import AppendixJ.ExactMatch178
import AppendixJ.ExactMatch179
import AppendixJ.ExactMatch187
import AppendixJ.ExactMatch188
import AppendixJ.ExactMatch198
import AppendixJ.ExactMatch213
import AppendixJ.MinusRequirements

/-! The eleven previously outstanding entries on the whole pivot plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

/-- Every entry is derived from the original jet, with its correction
where necessary. The five corrections are taken before either cut. -/
theorem residual (c : Domain s u a) : Minus.Residual s u a := by
  intro j h
  fin_cases j
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact comparison43 c
  · exact comparison47 c
  · exact comparison49 c
  · exact comparison56 c
  · exact comparison79 c
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact comparison178 c
  · exact comparison179 c
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact comparison187 c
  · exact comparison188 c
  · exact comparison198 c
  · exact comparison213 c

theorem comparison (c : Domain s u a) : Comparison s u a :=
  sufficient c (residual c)

end
end Ericksen.AppendixJ.Exact
