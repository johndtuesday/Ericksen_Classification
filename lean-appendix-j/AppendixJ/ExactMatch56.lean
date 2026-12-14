import AppendixJ.ExactTable56
import AppendixJ.ExactDefect56
import AppendixJ.ExactCondition37
import AppendixJ.MinusComparison

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

theorem corrected56 (z : V) :
    restricted a (quad a z ∘ source s u) 56 = block56 a r z := by
  change quad a z (source s u 56) - a^2 • quad a z (condition s u 37) = _
  rw [readM56 c hr,readH37 c hr]
  simp only [smul_eq_mul,M56,H37,block56]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

omit hr in
theorem comparison56 : Entry s u a 9 := by
  intro z
  change Minus.denominator a (radius s a) 9 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 56 =
      Minus.value a (radius s a) z Minus.q56
  rw [corrected56 c rfl,c.m,c.p]
  exact plane56 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
