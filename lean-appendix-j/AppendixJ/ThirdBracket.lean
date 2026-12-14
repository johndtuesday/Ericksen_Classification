import AppendixJ.ThirdVariation
import AppendixJ.QuadForces

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem cube_b (a : ℂ) (z : V) (i) : cube a z (bx i) = 0 := cube_X _ _ _
theorem cube_q (a : ℂ) (z : V) (i) : cube a z (qx i) = 0 := cube_X _ _ _
theorem cube_t (a : ℂ) (z : V) (i) : cube a z (tx i) = 0 := cube_X _ _ _

theorem bracket (s u a : ℂ) (z : V) (i k) :
    cube a z (labelJet (metric s u) bx qx i k) = 0 := by
  rw [labelJet,map_add,labelSymbol_linear,show cube a z ∘ qx = 0 from funext (cube_q a z)]
  generalize labelIndex i k = j
  fin_cases j <;> simp [labelPart,labelSymbol,cube_mul,cube_b,quad_b]

end
end Ericksen.AppendixJ.Third
