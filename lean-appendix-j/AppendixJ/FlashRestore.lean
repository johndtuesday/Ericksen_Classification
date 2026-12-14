import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients4
import AppendixJ.FlashCoefficients5
import AppendixJ.FlashCoefficients6

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem fromRestore (b : Place s u a) (R : Fin 27 → Expr) (t : Fin 2 → Expr) (j : Fin 3) (k : Fin 6) :
    (recover R t j k).realize a = restore (labelRatio (ascending s u)) (Expr.realize a ∘ R) (Expr.realize a ∘ t) j k := by
  fin_cases j <;> fin_cases k <;> simp only [recover,restore,Expr.realize,Function.comp_apply,eq1 b,eq44 b,eq47 b,eq51 b,eq52 b,eq53 b,eq54 b,eq55 b,eq56 b]

end
end Ericksen.AppendixJ.Collision
