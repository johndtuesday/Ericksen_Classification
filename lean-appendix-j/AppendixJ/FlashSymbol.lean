import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients4
import AppendixJ.FlashCoefficients5

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem fromSymbol (b : Place s u a) (q : Fin 6 → Expr) (k : Fin 27) :
    (symb k q).realize a = labelSymbol (labelRatio (ascending s u)) k (Expr.realize a ∘ q) := by
  fin_cases k <;> simp only [symb,labelSymbol,Expr.realize,Function.comp_apply,eq1 b,eq44 b,eq45 b,eq46 b,eq47 b,eq48 b,eq49 b,eq50 b]

end
end Ericksen.AppendixJ.Collision
