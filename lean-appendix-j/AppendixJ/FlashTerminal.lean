import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients5
import AppendixJ.FlashCoefficients6

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem fromTerminal (b : Place s u a) (B : Fin 3 → Fin 27 → Expr) (C : Fin 3 → Fin 6 → Expr) (j : Fin 3) (k : Fin 2) :
    (endField B C j k).realize a = terminal (labelRatio (ascending s u)) (fun i => Expr.realize a ∘ B i) (fun i => Expr.realize a ∘ C i) j k := by
  fin_cases j <;> fin_cases k <;> simp only [endField,terminal,Expr.realize,Function.comp_apply,eq47 b,eq52 b,eq57 b,eq58 b,eq59 b,eq60 b,eq61 b]

end
end Ericksen.AppendixJ.Collision
