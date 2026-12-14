import AppendixJ.EndptCover
import AppendixJ.AngleFactors

namespace Ericksen.AppendixJ.Ends
open Radix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def height (s u : ℝ) := (s-1)/(u-1)
variable {s u : ℝ} (spec : Angle.Simple s u)
include spec

theorem basic_ne : basic.read (height s u) u ≠ 0 := by
  have su : s ≠ u := by exact_mod_cast spec.su
  have u1 : u-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast spec.u1)
  have s1 : s-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast spec.s1)
  have h0 : height s u ≠ 0 := div_ne_zero s1 u1
  have h1 : height s u - 1 ≠ 0 := by
    rw [height,div_sub_one u1,sub_sub_sub_cancel_right]
    exact div_ne_zero (sub_ne_zero.mpr su) u1
  have e : height s u*(u-1)+1 = s := by rw [height,div_mul_cancel₀ _ u1,sub_add_cancel]
  simp only [basic,Form.read,Nat.cast_one,e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
    (by exact_mod_cast spec.u0)) (by exact_mod_cast spec.s0)

theorem special (eq : s = 2*u-1) : height s u = 2 := by
  have u1 : u-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast spec.u1)
  rw [height,div_eq_iff u1,eq]
  ring

theorem gates :
    (Gap.denominators s u 0 ≠ 0 → (gate .first).read (height s u) u ≠ 0) ∧
    (Gap.denominators s u 1 ≠ 0 → (gate .second).read (height s u) u ≠ 0) ∧
    (Gap.denominators s u 2 ≠ 0 → (gate .third).read (height s u) u ≠ 0) ∧
    (s = 2*u-1 → 17447*u-4688 ≠ 0 → (gate .gap).read (height s u) u ≠ 0) := by
  have b := basic_ne spec
  refine ⟨fun h => mul_ne_zero b h,fun h => mul_ne_zero b h,
    fun h => mul_ne_zero b (pow_ne_zero 2 h),?_⟩
  intro eq h
  have e : 2*u-1 ≠ 0 := by rw [← eq]; exact_mod_cast spec.s0
  simp only [gate,Form.read,Nat.cast_one,Nat.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast spec.u0) e) h

end
end Ericksen.AppendixJ.Ends
