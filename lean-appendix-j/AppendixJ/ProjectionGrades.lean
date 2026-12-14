import AppendixJ.ProjectionCenter

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

/-- Evaluate a homogeneous polynomial in the normalized coordinates
at any scale. The multiplier is determined by its weight. -/
theorem orbit_weight (φ : P →ₐ[ℂ] K) (u : K) {p : P}
    (h : IsWeightedHomogeneous cylinderWeight p n) :
    orbitEval φ u p = u ^ n * φ p := by
  classical
  have e : aeval (R := ℂ) (fun i => φ (X i)) = φ := by ext; simp
  conv_rhs => arg 2; rw [← e]
  rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← h (mem_support_iff.mp hd)]
  unfold orbitEval
  rw [aeval_monomial,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Finsupp.weight_apply,
    Finsupp.sum_fintype d (fun i c => c • cylinderWeight i) (fun _ => zero_nsmul _)]
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  ac_rfl

theorem orbit_coeff_zero (φ : P →ₐ[ℂ] K) (p : P)
    (van : ∀ u : K, u ≠ 0 → orbitEval φ u p = 0) (k : ℕ) :
    φ (weightedHomogeneousComponent cylinderWeight k p) = 0 := by
  classical
  let d := fun i => weightedHomogeneousComponent cylinderWeight i p
  let s := (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p).toFinset
  let q : Polynomial K := ∑ i ∈ s, Polynomial.monomial i (φ (d i))
  have eq (u : K) : q.eval u = orbitEval φ u p := by
    have dec : ∑ i ∈ s, d i = p := by
      have e := sum_weightedHomogeneousComponent cylinderWeight p
      rwa [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p)] at e
    change Polynomial.eval u (∑ i ∈ s, Polynomial.monomial i (φ (d i))) = _
    conv_rhs => rw [← dec]
    rw [Polynomial.eval_finset_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial,orbit_weight _ _
      (weightedHomogeneousComponent_isWeightedHomogeneous i p),mul_comm]
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have poly : Polynomial.X * q = 0 := by
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero,eq]
    by_cases h : u = 0
    · rw [h,zero_mul]
    · rw [van u h,mul_zero]
  have zero := (mul_eq_zero.mp poly).resolve_left Polynomial.X_ne_zero
  by_cases hk : k ∈ s
  · have c := congrArg (fun a : Polynomial K => a.coeff k) zero
    simpa [q,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,hk] using c
  · have h : d k = 0 := by
      by_contra nz
      exact hk ((Set.Finite.mem_toFinset _).mpr nz)
    change φ (d k) = 0
    rw [h,map_zero]

def GradedCone (Z : Ideal P) : Prop :=
  ∀ p ∈ Z, ∀ n, weightedHomogeneousComponent cylinderWeight n p ∈ Z

theorem GenericSlice.gradedCone (G : GenericSlice K Z) : GradedCone Z := by
  intro p hp n
  refine (G.dense _).mpr fun t ht => orbit_coeff_zero _ _ (fun u hu => ?_) n
  rw [orbit_comp]
  exact (G.dense p).mp hp _ (mul_ne_zero hu ht)

end Ericksen.AppendixJ
