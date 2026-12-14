import AppendixJ.JetTables

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {ι : Type}

theorem mass_le (s : Finset ι) (w : ι → ℤ) :
    (∑ i ∈ s, w i).natAbs ≤ ∑ i ∈ s, (w i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A vanishing integer with sufficiently small total coefficient
mass stays zero after replacing each place by an arbitrary weight.
Different terms may occupy the same place. -/
theorem decode (b : ℤ) (nz : b ≠ 0) (w : ι → ℤ)
    (s : Finset ι) (k : ι → ℕ) (n : ℕ) (hi : ∀ i ∈ s, k i ≤ n)
    (small : ∑ i ∈ s, (w i).natAbs < b.natAbs)
    (vanish : ∑ i ∈ s, w i * b^(k i) = 0)
    (f : ℕ → ℝ) : ∑ i ∈ s, (w i : ℝ) * f (k i) = 0 := by
  classical
  induction n generalizing k s f with
  | zero =>
    have h : ∑ i ∈ s, w i = 0 := by
      refine Eq.trans (sum_congr rfl ?_) vanish
      intro i e
      rw [Nat.eq_zero_of_le_zero (hi i e),pow_zero,mul_one]
    rw [← zero_mul (f 0),← Int.cast_zero,← h,Int.cast_sum,sum_mul]
    exact sum_congr rfl fun i e => by rw [Nat.eq_zero_of_le_zero (hi i e)]
  | succ n ih =>
    let p (i : ι) := k i = 0
    let r := s.filter (fun i => ¬p i)
    let v := ∑ i ∈ r, w i * b^(k i-1)
    have cut : ∑ i ∈ s.filter p, w i + v*b = 0 := by
      rw [← sum_filter_add_sum_filter_not s p] at vanish
      refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) vanish
      · exact sum_congr rfl fun i e => by rw [show k i = 0 from (mem_filter.mp e).2,pow_zero,mul_one]
      · unfold v
        rw [sum_mul]
        refine sum_congr rfl fun i e => ?_
        have ne : k i ≠ 0 := (mem_filter.mp e).2
        rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ne)]
    have sub (q : ι → Prop) [DecidablePred q] :
        ∑ i ∈ s.filter q, (w i).natAbs < b.natAbs :=
      lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) small
    have z : ∑ i ∈ s.filter p, w i = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ (lt_of_le_of_lt (mass_le _ w) (sub p))
      rw [eq_neg_of_add_eq_zero_left cut]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    rw [z,zero_add] at cut
    rw [← sum_filter_add_sum_filter_not s p]
    have low : ∑ i ∈ s.filter p, (w i : ℝ) * f (k i) = 0 := by
      rw [← zero_mul (f 0),← Int.cast_zero,← z,Int.cast_sum,sum_mul]
      exact sum_congr rfl fun i e => by rw [show k i = 0 from (mem_filter.mp e).2]
    rw [low,zero_add]
    have t := ih r (fun i => k i-1)
      (fun i e => Nat.sub_le_iff_le_add.mpr (hi i (mem_filter.mp e).1))
      (sub _) ((mul_eq_zero.mp cut).resolve_right nz) (fun m => f (m+1))
    refine Eq.trans (sum_congr rfl ?_) t
    intro i e
    have ne : k i ≠ 0 := (mem_filter.mp e).2
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ne)]

end
end Ericksen.AppendixJ.Radix
