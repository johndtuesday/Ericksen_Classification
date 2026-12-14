import AppendixJ.OrbitPolynomial

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1450000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "T" => Polynomial.X (R := ℂ)
variable {I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} (M : ComponentFields I B)


/-- The weighted orbit is an invariant algebraic curve if each
spatial column at its initial state is proportional to Euler. -/
theorem orbit_chain (χ : (P ⧸ I) →ₐ[ℂ] Polynomial ℂ) (D : Derivation ℂ (P ⧸ I) (P ⧸ I))
    (g : Polynomial ℂ)
    (slot : ∀ i, χ (D ((Ideal.Quotient.mkₐ ℂ I) (X i))) = g * Polynomial.derivative' (χ ((Ideal.Quotient.mkₐ ℂ I) (X i))))
    (a : P ⧸ I) : χ (D a) = g * Polynomial.derivative' (χ a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change χ (D ((Ideal.Quotient.mkₐ ℂ I) p)) = g * Polynomial.derivative' (χ.comp (Ideal.Quotient.mkₐ ℂ I) p)
  rw [quotient_polynomial_chain (Ideal.Quotient.mkₐ ℂ I) D,quotient_polynomial_chain (χ.comp (Ideal.Quotient.mkₐ ℂ I)) Polynomial.derivative']
  simp only [map_sum,map_mul,AlgHom.comp_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [slot,mul_left_comm]

variable {x : Fin 17 → ℂ} (χ : (P ⧸ I) →ₐ[ℂ] Polynomial ℂ)
  (comp : ∀ f, χ ((Ideal.Quotient.mkₐ ℂ I) f) = orbitPolynomial x f)
include M comp

theorem ComponentFields.orbit_euler (a : P ⧸ I) :
    χ (M.E a) = T * Polynomial.derivative' (χ a) := by
  refine orbit_chain χ M.E T ?_ a
  intro i
  rw [M.euler,comp,comp,orbitPolynomial_euler]

theorem ComponentFields.orbit_spatial (wt : ColumnWeights B) (j : Fin 3) {c : ℂ}
    (rate : (B.map (eval x)).col j = c • jetEuler x) (a : P ⧸ I) :
    χ (M.D j a) = (Polynomial.C c * T^2) * Polynomial.derivative' (χ a) := by
  refine orbit_chain χ (M.D j) (Polynomial.C c * T^2) ?_ a
  intro i
  have col : M.D j ((Ideal.Quotient.mkₐ ℂ I) (X i)) = (Ideal.Quotient.mkₐ ℂ I) (B i j) :=
    congrArg (fun H : Matrix (Fin 17) (Fin 3) (P ⧸ I) => H i j) M.columns
  have e : eval x (B i j) = c * (cylinderWeight i : ℂ) * x i := by
    rw [mul_assoc]
    exact congrFun rate i
  rw [col,comp,comp,orbitPolynomial_homogeneous x (wt i j),e,map_mul,map_mul,pow_succ]
  have h := orbitPolynomial_euler x i
  rw [eulerRows,map_mul,orbitPolynomial_C,orbitPolynomial_X] at h
  rw [orbitPolynomial_X]
  linear_combination Polynomial.C c * T * h

end Ericksen.AppendixJ
