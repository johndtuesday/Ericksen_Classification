import AppendixJ.AngleIdentities
import AppendixJ.ExceptionalCharts

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {s u b : ℂ}

theorem common_axis (h : Simple s u) (e : (E3 s u).eval b = 0)
    (f : (E4 s u).eval b = 0) : s*b^2 = 1 := by
  have eq := quartic_identity s u b
  rw [e,f,mul_zero,mul_zero,add_zero,eq_comm] at eq
  exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
    ((mul_eq_zero.mp eq).resolve_left h.hne))

theorem collision_parameter (h : Simple s u) (e : (E3 s u).eval b = 0)
    (ax : s*b^2 = 1) : u*b = -1 := by
  have non : b+1 ≠ 0 := by
    intro eq
    have t : b = -1 := by linear_combination eq
    exact h.s1 (by simpa [t] using ax)
  have factor : (s-1)*((s+u)*b+u+1) = 0 := by
    simp only [E3,eval_step,eval_C] at e
    linear_combination (3*s*b*(u-1)-(s*u+4*s-4*u-1))*ax - 3*e
  have z := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr h.s1)
  have t : (b+1)*(u*b+1) = 0 := by linear_combination b*z - ax
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp t).resolve_left non)

theorem collision_factors (h : Simple s u) (e : (E3 s u).eval b = 0)
    (f : (E4 s u).eval b = 0) :
    s = u^2 ∧ u*b = -1 ∧ (gp s u).eval b = 0 ∧ (D s u).eval b = 0 := by
  have ax := common_axis h e f
  have t := collision_parameter h e ax
  have ss : s = u^2 := calc
    s = s*(u*b)^2 := by rw [t]; ring
    _ = u^2*(s*b^2) := by ring
    _ = _ := by rw [ax,mul_one]
  refine ⟨ss,t,?_,?_⟩
  · simp only [gp,eval_step,eval_C,ss]
    linear_combination u*(u-1)*t
  · simp only [D,eval_step,eval_C]
    linear_combination H s u * ax - (s-1)*b/3 * ss

theorem collision_iff (h : Simple s u) :
    (E3 s u).eval b = 0 ∧ (E4 s u).eval b = 0 ↔ s = u^2 ∧ u*b = -1 := by
  constructor
  · rintro ⟨e,f⟩
    obtain ⟨ss,t,_⟩ := collision_factors h e f
    exact ⟨ss,t⟩
  rintro ⟨rfl,ub⟩
  have ax : A (u^2) b = 0 := by
    unfold A
    rw [← mul_pow,ub]; ring
  have d : (D (u^2) u).eval b = 0 := by
    simp only [D,eval_step,eval_C]
    unfold A at ax
    linear_combination H (u^2) u * ax
  have p : (gp (u^2) u).eval b = 0 := by
    simp only [gp,eval_step,eval_C]
    linear_combination u*(u-1)*ub
  have t := cubic_identity (u^2) u b
  rw [d,p,mul_zero,zero_mul,mul_zero,sub_zero,eq_comm] at t
  have e := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (by norm_num) h.hne)
  refine ⟨e,?_⟩
  have k := quartic_identity (u^2) u b
  rw [e,ax] at k
  linear_combination k/4

theorem ordinary_disjoint (h : Simple s u) (p : (gp s u).eval b ≠ 0)
    (e : (E3 s u).eval b = 0) : (E4 s u).eval b ≠ 0 :=
  fun f => p (collision_factors h e f).2.2.1

end
end Ericksen.AppendixJ.Angle
