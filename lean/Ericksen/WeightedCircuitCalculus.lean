import Ericksen.FrameScale
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Frame Compatibility

/-- An integer grading permits differentiation even when a variable has
larger weight than the input. Negative graded pieces then contain only zero. -/
abbrev CircuitGrade {n : ℕ} (w : Fin n → ℤ) (p : Poly n) (k : ℤ) :=
  IsWeightedHomogeneous w p k

/-- Rows in the determining equations have constant real coefficients. -/
theorem circuit_grade_row {n m : ℕ} {w : Fin n → ℤ} {k : ℤ} (a : Row m)
    {v : Fin m → Poly n} (h : ∀ j,CircuitGrade w (v j) k) : CircuitGrade w (row a v) k := by
  induction a with
  | nil => exact isWeightedHomogeneous_zero ℝ w k
  | cons head tail ih =>
    exact ((weightedHomogeneousSubmodule ℝ w k).smul_mem head.2 (h head.1) :
      CircuitGrade w (head.2 • v head.1) k).add ih

private theorem weight_map_slots {n m : ℕ} {w : Fin n → ℤ} {u : Fin m → ℤ}
    (v : Fin n → Fin m) (hv : ∀ i,u (v i)=w i) (s : Fin n →₀ ℕ) :
    Finsupp.weight u (s.mapDomain v)=Finsupp.weight w s := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add i b s _ _ ih => simp [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.weight_single,hv,ih]

/-- Renaming into a larger state preserves degree when every slot keeps its weight. -/
theorem circuit_grade_rename {n m : ℕ} {w : Fin n → ℤ} {u : Fin m → ℤ}
    {p : Poly n} {k : ℤ} (h : CircuitGrade w p k) (v : Fin n → Fin m)
    (hv : ∀ i,u (v i)=w i) : CircuitGrade u (rename v p) k := by
  classical
  have eq := congrArg (rename v) p.as_sum
  rw [eq,map_sum]
  apply IsWeightedHomogeneous.sum
  intro s hs
  rw [rename_monomial]
  exact isWeightedHomogeneous_monomial _ _ _ ((weight_map_slots v hv s).trans (h (mem_support_iff.mp hs)))

/-- The extended polynomial derivative raises degree by one when the
derivative of each state slot has degree one above the slot itself. -/
theorem circuit_grade_push {n m : ℕ} {w : Fin n → ℤ} {u : Fin m → ℤ} {p : Poly n} {k : ℤ}
    (h : CircuitGrade w p k) (v : Fin n → Fin m) (hv : ∀ i,u (v i)=w i)
    (q : Fin n → Poly m) (hq : ∀ i,CircuitGrade u (q i) (w i+1)) :
    CircuitGrade u (push v p q) (k+1) := by
  apply IsWeightedHomogeneous.sum
  intro i _
  have deriv := h.pderiv (i:=i) (n':=k-w i) (sub_add_cancel _ _)
  have prod := (circuit_grade_rename deriv v hv).mul (hq i)
  rwa [show k-w i+(w i+1)=k+1 by omega] at prod

/-- The circuit derivation on the full state equals the identity-embedding push. -/
theorem circuit_act_push {n : ℕ} (F : Fields n) (i : Fin 3) (p : Poly n) :
    act F i p=push id p (F i) := by
  classical
  have sumApply (S : Finset (Fin n)) (g : Fin n → Derivation ℝ (Poly n) (Poly n)) (q : Poly n) :
      (∑ j ∈ S,g j) q=∑ j ∈ S,g j q := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,ih,Derivation.add_apply]
  have eq : act F i=∑ j,F i j • pderiv j := by
    apply MvPolynomial.derivation_ext
    intro l
    simp [act,mkDerivation_X,sumApply,Derivation.smul_apply,pderiv_X,Pi.single_apply]
  rw [eq]
  simp [push,sumApply,Derivation.smul_apply,mul_comm]

/-- A determining word has degree equal to the seed degree plus its length. -/
theorem circuit_grade_word {n : ℕ} {w : Fin n → ℤ} {F : Fields n}
    (hf : ∀ i j,CircuitGrade w (F i j) (w j+1)) {p : Poly n} {k : ℤ}
    (hp : CircuitGrade w p k) (s : List (Fin 3)) :
    CircuitGrade w (word F s p) (k+(s.length:ℤ)) := by
  induction s with
  | nil => simpa [word] using hp
  | cons i s ih =>
    rw [word,circuit_act_push]
    simpa [add_assoc] using circuit_grade_push ih id (fun _ => rfl) _ (hf i)

end
end Ericksen.Plane
