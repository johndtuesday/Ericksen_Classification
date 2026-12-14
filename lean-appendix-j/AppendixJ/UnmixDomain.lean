import AppendixJ.UnmixRing
import AppendixJ.EndptParameters
import AppendixJ.EndptSeeds

/-! For the unmixed point use h = (s−1)/(u−1), keeping s as the other
parameter. The coefficients of the spatial derivatives use all five units.
No additional spectral restriction is imposed. -/
namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 3200000

variable {s u h : ℂ} (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

theorem rightDifference : u-1 = (s-1)/h := by
  obtain ⟨_,t⟩ := Ends.parameters spec
  rw [e] at t
  rw [t,add_sub_cancel_right]

theorem difference : s-u = (s-1)*(h-1)/h := by
  have hn := (Ends.parameters spec).1.1
  rw [e] at hn
  have t := rightDifference spec e
  rw [eq_div_iff hn] at t ⊢
  linear_combination -t

theorem spectrumRight : u = (h+s-1)/h := by
  have hn := (Ends.parameters spec).1.1
  rw [e] at hn
  have t := rightDifference spec e
  rw [eq_div_iff hn] at t ⊢
  linear_combination t

theorem regular : Check.Regular h s := by
  have t := (Ends.parameters spec).1
  rw [e] at t
  exact ⟨t.1,spec.s0,t.2.2,sub_ne_zero.mpr spec.s1,by
    rw [← (eq_div_iff t.1).mp (spectrumRight spec e)]
    exact mul_ne_zero spec.u0 t.1⟩

theorem gapValue : gap s u = 1/(h-1) := by rw [Ends.gap_height spec,e]

theorem ratioValue : ratio s u = s/(h-1) := by rw [ratio,gapValue spec e,mul_one_div]

omit spec e in
theorem flipScale : labelRatio (metric s u) = -Pivot.scale s u := by
  rw [metric_ratio,Pivot.scale,show 1-u = -(u-1) by ring,div_neg]

omit spec e in
theorem flipDifference (x : ℂ) : 1-x = -(x-1) := by ring

omit spec e in
theorem flipNegative (x : ℂ) : -x+1 = -(x-1) := by ring

end
end Ericksen.AppendixJ.Unmixed
