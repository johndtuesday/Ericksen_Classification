import AppendixJ.RadixScalar

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Nonzero factors on the ordered chamber. These hypotheses never
exclude the geometric progression. -/
structure Domain (s h u : ℝ) : Prop where
  eq : (s:ℂ) = 1 + (h:ℂ)*((u:ℂ)-1)
  s0 : (s:ℂ) ≠ 0
  s1 : (s:ℂ)-1 ≠ 0
  su : (s:ℂ)-(u:ℂ) ≠ 0
  u0 : (u:ℂ) ≠ 0
  u1 : 1-(u:ℂ) ≠ 0
  h0 : (h:ℂ) ≠ 0
  h1 : (h:ℂ)-1 ≠ 0
  rh : -(h:ℂ)+1 ≠ 0

def weight (s h u : ℝ) : ℂ := 4*(s:ℂ)*u*h*((h:ℂ)-1)

theorem Domain.unit {s h u} (ok : Domain s h u) : weight s h u ≠ 0 := by
  unfold weight
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ok.s0)
    ok.u0) ok.h0) ok.h1

theorem domain {s u : ℝ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u) :
    Domain s ((s-1)/(u-1)) u := by
  let h := (s-1)/(u-1)
  have hn : h < 0 := div_neg_of_neg_of_pos (sub_neg.mpr lo) (sub_pos.mpr hi)
  have hn' : h < 1 := hn.trans zero_lt_one
  have up := zero_lt_one.trans hi
  have e : s = 1+h*(u-1) := by rw [div_mul_cancel₀ _ (sub_pos.mpr hi).ne']; ring
  refine ⟨by exact_mod_cast e,by exact_mod_cast hs.ne',sub_ne_zero.mpr ?_,
    sub_ne_zero.mpr ?_,by exact_mod_cast up.ne',sub_ne_zero.mpr ?_,by exact_mod_cast hn.ne,
    sub_ne_zero.mpr ?_,?_⟩
  · exact_mod_cast lo.ne
  · exact_mod_cast (lo.trans hi).ne
  · exact_mod_cast hi.ne
  · exact_mod_cast hn'.ne
  · rw [neg_add_eq_sub]
    exact sub_ne_zero.mpr (by exact_mod_cast hn'.ne')

end
end Ericksen.AppendixJ.Radix
