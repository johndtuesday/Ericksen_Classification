import AppendixJ.ExactTable79
import AppendixJ.ExactSpatial0_0
import AppendixJ.ExactLower
import AppendixJ.ExactCondition0
import AppendixJ.ExactDefect52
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

theorem corrected79 (z : V) :
    restricted a (quad a z ∘ source s u) 79 = block79 a r z := by
  change quad a z (spatial (metric s u) 0 (condition s u 0)) + (6:ℂ) • quad a z (source s u 0) - (6:ℂ) • quad a z (condition s u 0) - quad a z (source s u 52) = _
  rw [readDv0_0 c hr,readA0 c hr,readH0 c hr,readM52 c hr]
  simp only [smul_eq_mul,Dv0_0,A0,H0,M52,block79]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

omit hr in
theorem comparison79 : Entry s u a 10 := by
  intro z
  change Minus.denominator a (radius s a) 10 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 79 =
      Minus.value a (radius s a) z Minus.q79
  rw [corrected79 c rfl,c.m,c.p]
  exact plane79 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
