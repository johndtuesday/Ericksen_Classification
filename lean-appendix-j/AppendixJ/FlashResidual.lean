import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients5
import AppendixJ.FlashCoefficients6
import AppendixJ.FlashCoefficients7
import AppendixJ.FlashCoefficients8

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem fromResidual (b : Place s u a) (B : Fin 3 → Fin 27 → Expr) (C : Fin 3 → Fin 6 → Expr) (j : Fin 45) :
    (compat B C j).realize a = Jet.residual (labelRatio (ascending s u)) (fun i => Expr.realize a ∘ B i) (fun i => Expr.realize a ∘ C i) j := by
  fin_cases j <;> simp only [compat,Jet.residual,Expr.realize,Function.comp_apply,eq5 b,eq47 b,eq52 b,eq57 b,eq58 b,eq59 b,eq60 b,eq62 b,eq63 b,eq64 b,eq65 b,eq66 b,eq67 b,eq68 b,eq69 b,eq70 b,eq71 b,eq72 b]

end
end Ericksen.AppendixJ.Collision
