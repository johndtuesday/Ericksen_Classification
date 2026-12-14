import AppendixJ.HeisenbergMinors

namespace Ericksen.AppendixJ
open scoped BigOperators

/-- The value of a bivariate coefficient table after orienting its common
sign. Only the recorded nonzero terms are used. -/
noncomputable def chamberValue {n : ℕ} (c : Fin n → ℤ) (e : Fin n → ℕ × ℕ) (x y : ℝ) : ℝ :=
  ∑ i, (c i : ℝ)*x^(e i).1*y^(e i).2

theorem chamberValue_pos {n : ℕ} [NeZero n] (c : Fin n → ℤ) (e : Fin n → ℕ × ℕ)
    (positive : ∀ i, 0 < c i) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < chamberValue c e x y := by
  apply Finset.sum_pos
  · intro i _
    have : (0 : ℝ) < c i := by exact_mod_cast positive i
    positivity
  · exact Finset.univ_nonempty

/-- The two determinant factorizations suffice throughout the chamber.
Nonzero units absorb row and column rescalings, cleared denominators and
the choice of overall sign. The arithmetic table and factor identities
are the outputs of the two-minor replay. -/
theorem heisenberg_minor_cover {s u : ℝ} (hs : 0 < s) (hs1 : s < 1) (hu : 1 < u)
    (ordinary progression : ℂ) (c : Fin 132 → ℤ) (exps : Fin 132 → ℕ × ℕ)
    (q : Fin 15 → ℤ) (pc : ∀ i, 0 < c i) (pq : ∀ i, 0 < q i)
    (first : ∃ unit : ℂˣ, ordinary = unit * ((((s-1)/(u-1))*u+1 : ℝ) : ℂ) *
      (chamberValue c exps (1/s-1) (u-1) : ℝ))
    (second : s*u = 1 → ∃ unit : ℂˣ, progression = unit *
      (chamberValue q (fun i => (0,(i : ℕ))) 1 (u-1) : ℝ)) :
    (s*u ≠ 1 → ordinary ≠ 0) ∧ (s*u = 1 → progression ≠ 0) := by
  obtain ⟨_,_,_,uy,_,ratio,xpos⟩ := heisenberg_chamber hs hs1 hu
  have ypos : 0 < u-1 := by linarith
  constructor
  · intro off
    obtain ⟨unit,eq⟩ := first
    rw [eq]
    apply mul_ne_zero (mul_ne_zero unit.ne_zero ?_) ?_
    · exact_mod_cast (mt ratio.mp off)
    · exact_mod_cast (chamberValue_pos c exps pc xpos ypos).ne'
  · intro on
    obtain ⟨unit,eq⟩ := second on
    rw [eq]
    apply mul_ne_zero unit.ne_zero
    exact_mod_cast (chamberValue_pos q _ pq zero_lt_one ypos).ne'

end Ericksen.AppendixJ
