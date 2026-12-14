import Ericksen.WeightedCircuitCalculus

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Frame Compatibility

private theorem monomial_scale {n : ℕ} {R A : Type*} [CommSemiring R] [CommSemiring A]
    (g : R →+* A) (w : Fin n → ℕ) (x : Fin n → A) (t : A) (s : Fin n →₀ ℕ) (r : R) :
    eval₂ g (fun i => t^(w i)*x i) (monomial s r)=
      t^(Finsupp.weight w s)*eval₂ g x (monomial s r) := by
  classical
  rw [eval₂_monomial,eval₂_monomial]
  rw [Finsupp.prod_fintype s (fun i e => (t^(w i)*x i)^e) (fun _ => pow_zero _),
    Finsupp.prod_fintype s (fun i e => (x i)^e) (fun _ => pow_zero _)]
  rw [Finsupp.weight_apply,Finsupp.sum_fintype s (fun i e => e • w i) (fun _ => zero_nsmul _)]
  simp only [mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  ac_rfl

/-- Integer and natural monomial weights agree under the canonical inclusion. -/
theorem circuit_weight_int_cast {n : ℕ} (w : Fin n → ℕ) (s : Fin n →₀ ℕ) :
    Finsupp.weight (fun j => (w j:ℤ)) s=(Finsupp.weight w s:ℤ) := by
  simp only [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => zero_nsmul _),nsmul_eq_mul]
  push_cast
  rfl

/-- Homogeneous evaluation under weighted scaling, including at zero and over
arbitrary commutative semirings. The source and target coefficient rings may differ. -/
theorem weighted_evaluation_law {n : ℕ} {R A : Type*} [CommSemiring R] [CommSemiring A]
    (g : R →+* A) (w : Fin n → ℕ) {k : ℕ} {p : MvPolynomial (Fin n) R}
    (h : IsWeightedHomogeneous (fun i => (w i:ℤ)) p (k:ℤ)) (x : Fin n → A) (t : A) :
    eval₂ g (fun i => t^(w i)*x i) p=t^k*eval₂ g x p := by
  classical
  change eval₂Hom g _ p=t^k*eval₂Hom g x p
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have eq : Finsupp.weight w s=k := by
    exact_mod_cast (circuit_weight_int_cast w s).symm.trans (h (mem_support_iff.mp hs))
  change eval₂ g _ (monomial s _)=t^k*eval₂ g x (monomial s _)
  rw [monomial_scale,eq]

/-- Evaluation commutes with natural weighted degree over any commutative semiring. -/
theorem natural_weight_evaluation {n : ℕ} {R A : Type*} [CommSemiring R] [CommSemiring A]
    (g : R →+* A) (w : Fin n → ℕ) {k : ℕ} {p : MvPolynomial (Fin n) R}
    (h : IsWeightedHomogeneous w p k) (x : Fin n → A) (t : A) :
    eval₂ g (fun i => t^(w i)*x i) p=t^k*eval₂ g x p := by
  apply weighted_evaluation_law
  intro s hs
  rw [circuit_weight_int_cast,h hs]

end
end Ericksen.Plane
