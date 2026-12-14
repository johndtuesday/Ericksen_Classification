import AppendixJ.MinusSections
import AppendixJ.MinusMatch3
import AppendixJ.MinusMatch5
import AppendixJ.MinusMatch26
import AppendixJ.MinusMatch32
import AppendixJ.MinusMatch37
import AppendixJ.MinusMatch41
import AppendixJ.MinusMatch105
import AppendixJ.MinusMatch156
import AppendixJ.MinusMatch171
import AppendixJ.MinusMatch181
import AppendixJ.MinusMatch182

namespace Ericksen.AppendixJ.Minus
noncomputable section

/-- Original coframe indices, common to both negative sections. -/
def remaining : List (Fin 214) :=
  [43,47,49,56,79,178,179,187,188,198,213]

def Residual (s u a : ℂ) : Prop :=
  ∀ j : Fin 22, index j ∈ remaining → Entry s u a j

theorem sufficient {s u a : ℂ} (c : Domain s u a) (p : Residual s u a) :
    Comparison s u a := by
  intro j
  fin_cases j
  · exact comparison3 c
  · exact comparison5 c
  · exact comparison26 c
  · exact comparison32 c
  · exact comparison37 c
  · exact comparison41 c
  · exact p 6 (by decide +kernel)
  · exact p 7 (by decide +kernel)
  · exact p 8 (by decide +kernel)
  · exact p 9 (by decide +kernel)
  · exact p 10 (by decide +kernel)
  · exact comparison105 c
  · exact comparison156 c
  · exact comparison171 c
  · exact p 14 (by decide +kernel)
  · exact p 15 (by decide +kernel)
  · exact comparison181 c
  · exact comparison182 c
  · exact p 18 (by decide +kernel)
  · exact p 19 (by decide +kernel)
  · exact p 20 (by decide +kernel)
  · exact p 21 (by decide +kernel)

end
end Ericksen.AppendixJ.Minus
