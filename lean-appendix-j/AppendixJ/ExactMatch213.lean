import AppendixJ.ExactTable213
import AppendixJ.ExactSpatial2_44
import AppendixJ.ExactSpatial2_37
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

theorem corrected213 (z : V) :
    restricted a (quad a z ∘ source s u) 213 = block213 a r z := by
  change quad a z (spatial (metric s u) 2 (condition s u 44)) - a^2 • quad a z (spatial (metric s u) 2 (condition s u 37)) = _
  rw [readDv2_44 c hr,readDv2_37 c hr]
  simp only [smul_eq_mul,Dv2_44,Dv2_37,block213]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

omit hr in
theorem comparison213 : Entry s u a 21 := by
  intro z
  change Minus.denominator a (radius s a) 21 *
    restricted a (quad a (Minus.plane a (gap s u) (ratio s u) z) ∘ source s u) 213 =
      Minus.value a (radius s a) z Minus.q213
  rw [corrected213 c rfl,c.m,c.p]
  exact plane213 (regular c rfl) z

end
end Ericksen.AppendixJ.Exact
