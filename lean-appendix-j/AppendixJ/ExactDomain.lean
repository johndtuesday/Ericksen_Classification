import AppendixJ.ExactRing
import AppendixJ.MinusScale

/-! Change of spectral coordinates at the negative exceptional angle.
All denominators follow from simplicity and the vanishing pivot. In
particular this argument is valid also at r = 1. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

theorem regular : Regular a r := by
  subst r
  refine ⟨c.nz,c.units.scale,c.units.first,c.units.second,?_⟩
  rw [radius,← sub_one_mul]
  exact mul_ne_zero (sub_ne_zero.mpr c.spec.s1) (pow_ne_zero _ c.nz)

theorem spectrumLeft : s = r/a^4 := by
  subst r
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ c.nz)).symm

theorem spectrumRight : u = r*(a^2+1)/(a^2*(a^2+r)) := by
  subst r
  rw [c.data.eu,c.m,c.p]
  field_simp [c.nz,c.units.scale,c.units.second]
  ring

theorem leftDifference : s-1 = (r-a^4)/a^4 := by
  rw [spectrumLeft c hr]
  field_simp [c.nz]

theorem rightDifference : u-1 = (r-a^4)/(a^2*(a^2+r)) := by
  rw [spectrumRight c hr]
  have h := (regular c hr).2.2.2.1
  field_simp [c.nz]
  ring

theorem difference : s-u = r*(r-a^4)/(a^4*(a^2+r)) := by
  rw [spectrumLeft c hr,spectrumRight c hr]
  have h := (regular c hr).2.2.2.1
  field_simp [c.nz]
  ring

theorem scaleValue : Pivot.scale s u = (a^2+r)/a^2 := c.h.trans (by rw [hr])

theorem scaleDifference : Pivot.scale s u - 1 = r/a^2 := by
  rw [scaleValue c hr]
  field_simp [c.nz]

theorem scaleNegative : -Pivot.scale s u + 1 = -(r/a^2) := by
  rw [← scaleDifference c hr]
  ring

omit c hr in
theorem flipScale : labelRatio (metric s u) = -Pivot.scale s u := by
  rw [metric_ratio,Pivot.scale,show 1-u = -(u-1) by ring,div_neg]

omit c hr in
theorem flipDifference (x : ℂ) : 1-x = -(x-1) := by ring

end
end Ericksen.AppendixJ.Exact
