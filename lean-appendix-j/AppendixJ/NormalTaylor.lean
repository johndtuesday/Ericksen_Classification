import AppendixJ.NormalLinear
import Mathlib.Algebra.MvPolynomial.Funext

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def firstForm (a : ℂ) (p : P) : P :=
  ∑ j, C (atC a (pderiv j p)) * cutVar j

variable (a : ℂ)

theorem eval_form (z : V) (p : P) :
    eval z (firstForm a p) = varC a (mask z) p := by
  simp [firstForm,var_sum,cutVar,mask,apply_ite (eval z)]

theorem form_center (p : P) : firstForm a p ∈ Section.vars 17 := by
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_left
  unfold cutVar
  split
  · exact Ideal.zero_mem _
  · exact Ideal.subset_span (Set.mem_range_self _)

theorem form_mul (p q : P) : firstForm a (p*q) =
    C (atC a p)*firstForm a q + firstForm a p*C (atC a q) := by
  apply MvPolynomial.funext
  intro x
  simp only [map_mul,map_add,eval_C,eval_form,var_mul]

theorem linear_part (p : P) :
    translated a p - C (atC a p) - firstForm a p ∈ small := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [translated,firstForm,atC]
  | add p q hp hq =>
    have h := small.add_mem hp hq
    have e : firstForm a (p+q) = firstForm a p+firstForm a q := by
      simp [firstForm,add_mul,Finset.sum_add_distrib]
    rw [e,map_add,map_add]
    unfold translated at *
    rw [map_add,add_sub_add_comm,add_sub_add_comm]
    exact h
  | mul_X p i hp =>
    let π := Ideal.Quotient.mk small
    have e : π (translated a p) = π (C (atC a p)) + π (firstForm a p) := by
      have hh : π (translated a p - C (atC a p) - firstForm a p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hp
      rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add'] at hh
      exact hh
    have h : firstForm a (X i) = cutVar i := by
      apply MvPolynomial.funext
      intro y
      rw [eval_form,var_X]
      simp [cutVar,mask,apply_ite (eval y)]
    have ki : π (cutVar i) = π (X i) := by
      unfold cutVar
      split_ifs with hi
      · rw [map_zero,eq_comm]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply (show cuts ≤ small from le_sup_left)
        apply Ideal.subset_span
        rcases hi with rfl|rfl|rfl <;> simp
      · rfl
    have zero : π (firstForm a p)*π (X i) = 0 := by
      rw [← map_mul]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (show Section.vars 17^2 ≤ small from le_sup_right)
      rw [pow_two]
      exact Ideal.mul_mem_mul (form_center a p) (Ideal.subset_span (Set.mem_range_self _))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [form_mul,h,map_mul,at_X,map_mul,translated,map_mul,bind₁_X_right]
    change π (translated a p * _ - _ - _) = 0
    simp only [map_sub,map_mul,map_add,e,ki]
    linear_combination zero

theorem compare {p q : P} {b : ℂ} (v : atC a p = 0)
    (e : ∀ z, b * varC a (mask z) p = eval z q) :
    C b * translated a p - q ∈ small := by
  have h : C b * firstForm a p = q := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,eval_C,eval_form,e]
  have t := linear_part a p
  rw [v,map_zero,sub_zero] at t
  rw [← h,← mul_sub]
  exact small.mul_mem_left _ t

end
end Ericksen.AppendixJ.Normal
