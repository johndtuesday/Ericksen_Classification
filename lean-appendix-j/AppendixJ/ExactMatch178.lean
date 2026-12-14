import AppendixJ.ExactTable178
import AppendixJ.ExactSpatial0_33
import AppendixJ.ExactCondition33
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

theorem corrected178 (z : V) :
    restricted a (quad a z ∘ source s u) 178 = block178 a r z := by
  change quad a z (spatial (metric s u) 0 (condition s u 33)) - (2:ℂ) • quad a z (condition s u 33) = _
  rw [readDv0_33 c hr,readH33 c hr]
  simp only [smul_eq_mul,Dv0_33,H33,block178]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

omit hr in
theorem comparison178 : Entry s u a 14 := by
  intro z
  change Minus.denominator a (radius s a) 14 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 178 =
      Minus.value a (radius s a) z Minus.q178
  rw [corrected178 c rfl,c.m,c.p]
  exact plane178 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
