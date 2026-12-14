import AppendixJ.MinusUncut

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (c : Domain s u a)
include c

theorem Domain.p : ratio s u = 1/a^2 := by
  exact (eq_div_iff (pow_ne_zero _ c.nz)).mpr c.loss

theorem Domain.m : gap s u = a^2 / radius s a := by
  apply (eq_div_iff c.units.scale).mpr
  unfold radius
  have e : s*gap s u*a^2 = 1 := c.loss
  linear_combination a^2*e

theorem Domain.h : Pivot.scale s u = (a^2+radius s a)/a^2 := by
  rw [c.data.eh,c.m]
  field_simp [c.nz,c.units.scale]

end
end Ericksen.AppendixJ.Minus
