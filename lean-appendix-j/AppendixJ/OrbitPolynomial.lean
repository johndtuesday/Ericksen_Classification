import AppendixJ.StateAlternative

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1250000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "T" => Polynomial.X (R := ℂ)
variable (x : Fin 17 → ℂ)

noncomputable def orbitPolynomial : P →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun n => T ^ cylinderWeight n * Polynomial.C (x n))

theorem orbitPolynomial_X (i : Fin 17) :
    orbitPolynomial x (X i) = T ^ cylinderWeight i * Polynomial.C (x i) :=
  aeval_X _ i

theorem orbitPolynomial_C (c : ℂ) :
    orbitPolynomial x (C c) = Polynomial.C c :=
  aeval_C _ c

noncomputable def readingEval : P →ₐ[ℂ] ℂ :=
  { eval x with commutes' := fun r => eval_C r }

theorem orbitPolynomial_eval (p : P) (t : ℂ) :
    Polynomial.eval t (orbitPolynomial x p) = orbitEval (readingEval x) t p := by
  have eq : (Polynomial.aeval t).comp (orbitPolynomial x) = orbitEval (readingEval x) t := by
    ext i
    simp [orbitPolynomial_X,Polynomial.coe_aeval_eq_eval,orbit_variable,readingEval]
    exact mul_comm _ _
  exact (congrFun (Polynomial.coe_aeval_eq_eval t) _).symm.trans (DFunLike.congr_fun eq p)

theorem orbitPolynomial_homogeneous {p : P} {n : ℕ}
    (h : IsWeightedHomogeneous cylinderWeight p n) :
    orbitPolynomial x p = T ^ n * Polynomial.C (eval x p) := by
  apply Polynomial.funext
  intro t
  rw [orbitPolynomial_eval,orbit_weight _ _ h]
  simp [readingEval]
  exact mul_comm _ _

theorem orbitPolynomial_hit {Z : Ideal P} (graded : GradedCone Z) (hit : x ∈ zeroLocus Z) :
    Z ≤ RingHom.ker (orbitPolynomial x).toRingHom := by
  intro p hp
  change orbitPolynomial x p = 0
  apply Polynomial.funext
  intro t
  rw [orbitPolynomial_eval,Polynomial.eval_zero]
  exact graded.orbit_closed (readingEval x) t (fun f hf => hit f hf) hp

theorem orbitPolynomial_euler (i : Fin 17) :
    orbitPolynomial x (eulerRows i) =
      T * Polynomial.derivative' (orbitPolynomial x (X i)) := by
  rw [eulerRows,map_mul,orbitPolynomial_C,orbitPolynomial_X]
  change _ = T * Polynomial.derivative _
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,Polynomial.derivative_X_pow]
  have pos : 0 < cylinderWeight i := by fin_cases i <;> decide
  conv_lhs => rhs; lhs; rw [show cylinderWeight i = cylinderWeight i - 1 + 1 by omega,pow_succ]
  ring

end Ericksen.AppendixJ
