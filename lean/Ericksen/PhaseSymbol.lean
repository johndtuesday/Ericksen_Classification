import Ericksen.GeneratorForms

namespace Ericksen.Phase
open Ericksen.Local Matrix
noncomputable section

abbrev P := Fin 2 → ℝ
abbrev Sym := Fin 3 → ℝ
abbrev Rows := Fin 2 → P

/-- A symmetric binary form uses its entries 00,01,11. Rows of a Jacobian
are indexed first by differentiation direction and then by covector component. -/
def symRows (s : Sym) : Rows := ![![s 0,s 1],![s 1,s 2]]
def discr (s : Sym) := s 0*s 2 - s 1^2
def quad (s : Sym) (x : P) := s 0*x 0^2 + 2*s 1*x 0*x 1 + s 2*x 1^2
def symbol (s : Sym) : Sym := ![s 0,2*s 1,s 2]
def contraction (s : Sym) (J : Rows) := s 0*J 0 0 + s 1*(J 0 1+J 1 0) + s 2*J 1 1
def curl (J : Rows) := J 1 0-J 0 1
def normal (a b : Sym) : Sym := crossProduct (symbol a) (symbol b)
def independent (a b : Sym) : Prop := normal a b ≠ 0

private lemma sqNorm_pos {n : Sym} (hn : n ≠ 0) : 0 < dot n n := by
  have h : 0 ≤ dot n n := Finset.sum_nonneg (fun i _ => mul_self_nonneg (n i))
  apply lt_of_le_of_ne h
  intro he
  apply hn; funext i
  have q := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (n j))).mp he.symm i (Finset.mem_univ _)
  simpa using q

/-- The missing symbol has strictly negative determinant for an elliptic first
form and two independent contractions. In particular commuting derivatives can
solve for both derivatives of its coefficient. -/
theorem normal_det_neg (a b : Sym) (ha : 0 < a 0) (hdet : 0 < discr a)
    (hind : independent a b) : discr (normal a b) < 0 := by
  let n := normal a b
  have trace : a 0*n 0 + 2*a 1*n 1 + a 2*n 2 = 0 := by
    simp [n,normal,symbol,crossProduct]; ring
  have identity : a 0^2 * discr n = -((a 0*n 1+a 1*n 2)^2 + discr a * n 2^2) := by
    unfold discr
    linear_combination (a 0*n 2)*trace
  by_contra! h
  have non := mul_nonneg (sq_nonneg (a 0)) h
  have sumzero : (a 0*n 1+a 1*n 2)^2 + discr a*n 2^2 = 0 := by
    nlinarith only [identity, non, sq_nonneg (a 0*n 1+a 1*n 2), mul_nonneg hdet.le (sq_nonneg (n 2))]
  obtain ⟨hs,ht⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))).mp sumzero
  have t : n 2 = 0 := by simpa [hdet.ne'] using ht
  have s : n 1 = 0 := by simpa [t,ha.ne'] using hs
  have r : n 0 = 0 := by simpa [t,s,ha.ne'] using trace
  apply hind; change n = 0; funext i
  fin_cases i <;> assumption

def freePart (a b : Sym) (J : Rows) :=
  dot (normal a b) ![J 0 0,J 0 1,J 1 1] / dot (normal a b) (normal a b)

/-- Particular solution expressed in the curl and the two measured contractions. -/
def particular (a b : Sym) (c s t : ℝ) : Rows :=
  let n := normal a b
  let q := fun i => ((s-a 1*c)*crossProduct (symbol b) n i +
    (t-b 1*c)*crossProduct n (symbol a) i) / dot n n
  ![![q 0,q 1],![q 1+c,q 2]]

theorem reconstruct (a b : Sym) (h : independent a b) (J : Rows) :
    J = particular a b (curl J) (contraction a J) (contraction b J) +
      freePart a b J • symRows (normal a b) := by
  have nz := (sqNorm_pos h).ne'
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [particular,freePart,symRows,curl,contraction] <;>
    field_simp [nz] <;> simp [normal,symbol,crossProduct,dot,Fin.sum_univ_three] <;> ring

/-- A nonzero null vector of a nonsingular real symmetric binary form makes
the determinant strictly negative. -/
theorem indefinite_of_null (Q : Sym) (x : P) (hn : x ≠ 0) (det : discr Q ≠ 0)
    (null : quad Q x = 0) : discr Q < 0 := by
  have pair : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! e; apply hn; funext i; fin_cases i <;> simp [e]
  unfold quad at null
  by_contra! ge
  have pos := lt_of_le_of_ne ge (Ne.symm det)
  rcases pair with h | h
  · have id : (Q 1*x 0+Q 2*x 1)^2 + discr Q*x 0^2 = 0 := by unfold discr; linear_combination Q 2*null
    linarith [sq_nonneg (Q 1*x 0+Q 2*x 1),mul_pos pos (sq_pos_of_ne_zero h)]
  · have id : (Q 0*x 0+Q 1*x 1)^2 + discr Q*x 1^2 = 0 := by unfold discr; linear_combination Q 0*null
    linarith [sq_nonneg (Q 0*x 0+Q 1*x 1),mul_pos pos (sq_pos_of_ne_zero h)]

end
end Ericksen.Phase
