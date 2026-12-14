import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Polynomial

/-- J.5.3. On the independent section the conic and cubic force the origin
whenever the common-root obstruction is nonzero. -/
theorem conic_cubic_isolation {K : Type*} [Field K] {x t B C k : K}
    (conic : x^2 + B*x*t + C*t^2 = 0) (cubic : t^2*(x+k*t) = 0)
    (ordinary : k^2 - B*k + C ≠ 0) : x = 0 ∧ t = 0 := by
  rcases mul_eq_zero.mp cubic with ht | hx
  · have h : t = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ht
    simp [h] at conic ⊢
    exact conic
  · have h : x = -(k*t) := eq_neg_of_add_eq_zero_left hx
    have prod : (k^2 - B*k + C) * t^2 = 0 := by
      rw [h] at conic
      linear_combination conic
    have ht : t = 0 := by simpa using (mul_eq_zero.mp prod).resolve_left ordinary
    simp [h, ht]

/-- A finite projective coordinate plus the unmixed point at infinity. -/
noncomputable def exceptionalAngles (p : ℂ[X]) : Finset (Option ℂ) := by
  classical
  exact insert none (insert (some 0) ((p.comp (X^2)).roots.toFinset.image some))

theorem exceptionalAngles_card (p : ℂ[X]) :
    (exceptionalAngles p).card ≤ 2 * p.natDegree + 2 := by
  classical
  calc
    _ ≤ ((p.comp (X^2)).roots.toFinset.image some).card + 1 + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
    _ ≤ (p.comp (X^2)).natDegree + 1 + 1 := by
      gcongr
      exact (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    _ = _ := by simp [natDegree_comp, Nat.mul_comm, Nat.add_assoc]

theorem mem_exceptionalAngles (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) :
    some a ∈ exceptionalAngles p ↔ a = 0 ∨ p.eval (a^2) = 0 := by
  classical
  have hn : p.comp (X^2) ≠ 0 := by
    exact fun h => hp ((expand_eq_zero (by decide : 0 < 2)).mp h)
  simp [exceptionalAngles, mem_roots hn, IsRoot.def, eval_comp]

/-- Fixed spectrum first: a nonzero obstruction always leaves a finite nonzero angle. -/
theorem exists_ordinary_angle (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ p.eval (a^2) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_not_mem_finset
    (insert (0 : ℂ) (p.comp (X^2)).roots.toFinset)
  refine ⟨a, fun h => ha (by simp [h]), fun h => ha ?_⟩
  have mem := (mem_exceptionalAngles p hp a).2 (Or.inr h)
  simpa [exceptionalAngles] using mem

/-- The two numerical counts used in J.S3 and after the E₃ exclusion. A
certificate supplies the polynomial and the relevant fixed-spectrum degree bound. -/
theorem exceptional_counts {p q : ℂ[X]} (allFactors : p.natDegree ≤ 18)
    (afterE3 : q.natDegree ≤ 15) :
    (exceptionalAngles p).card ≤ 38 ∧ (exceptionalAngles q).card ≤ 32 := by
  have hp := exceptionalAngles_card p
  have hq := exceptionalAngles_card q
  omega

end Ericksen.AppendixJ
