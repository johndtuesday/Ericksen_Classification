import AppendixJ.ReadingField

set_option maxHeartbeats 1100000
namespace Ericksen.AppendixJ
open MvPolynomial
variable {I : Type*} [Fintype I] {K : Type*} [Field K] [Algebra ℂ K]

omit [Fintype I] in
theorem coefficient_euler_slot (p : MvPolynomial I ℂ) (s : I →₀ ℕ) (i : I) :
    coeff s (X i * pderiv i p) = (s i : ℂ) * coeff s p := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum,X_mul_pderiv_monomial,coeff_sum,coeff_smul,
    coeff_monomial]
  simp only [nsmul_eq_mul,mul_ite,mul_zero]
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ ne
    simp [ne]
  · intro h
    simp [show coeff s p = 0 from not_ne_iff.mp (mt mem_support_iff.mpr h)]

omit [Fintype I] in
theorem constant_of_zero_partials (p : MvPolynomial I ℂ) (zero : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext s
  rw [coeff_C]
  split
  · subst s; rfl
  · have ne : s ≠ 0 := Ne.symm (by assumption)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (s : I → ℕ) ≠ 0 from
      fun e => ne (DFunLike.ext' e))
    have nz : (s i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    have h := coefficient_euler_slot p s i
    rw [zero,mul_zero,coeff_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left nz

/-- A nonzero partial derivative loses one unit of total degree. -/
theorem partial_support_bound (p : MvPolynomial I ℂ) {b : ℕ}
    (bound : ∀ s ∈ p.support, (∑ i, s i) < b+1) (i : I) :
    ∀ s ∈ (pderiv i p).support, (∑ j, s j) < b := by
  classical
  intro s hs
  have e := coefficient_euler_slot p (Finsupp.single i 1 + s) i
  rw [coeff_X_mul] at e
  have nz := mem_support_iff.mp hs
  rw [e] at nz
  have h := bound _ (mem_support_iff.mpr (right_ne_zero_of_mul nz))
  simp [Finset.sum_add_distrib,Finsupp.single_apply] at h
  omega

/-- In characteristic zero a relation whose kernel is stable under all
partial derivatives must vanish. Differentiate down to its constants. -/
theorem zero_of_stable_relations (x : I → K)
    (stable : ∀ p : MvPolynomial I ℂ, aeval x p = 0 → ∀ i, aeval x (pderiv i p) = 0)
    (b : ℕ) (p : MvPolynomial I ℂ) (hp : aeval x p = 0)
    (bound : ∀ s ∈ p.support, (∑ i, s i) < b) : p = 0 := by
  induction b generalizing p with
  | zero =>
    by_contra ne
    obtain ⟨s,hs⟩ := exists_coeff_ne_zero ne
    exact Nat.not_lt_zero _ (bound s (mem_support_iff.mpr hs))
  | succ b ih =>
    have h := constant_of_zero_partials p
      (fun i => ih _ (stable p hp i) (partial_support_bound p bound i))
    rw [h,aeval_C] at hp
    have zero := (map_eq_zero_iff _ (algebraMap ℂ K).injective).mp hp
    rw [h,zero,map_zero]

/-- Derivations dual to the selected axes certify their algebraic
independence without a dimension or a separability assumption. -/
theorem independent_of_dual_derivations [DecidableEq I] (x : I → K)
    (D : I → Derivation ℂ K K)
    (dual : ∀ i j, D i (x j) = (Pi.single i 1 : I → K) j) :
    AlgebraicIndependent ℂ x := by
  have stable (p : MvPolynomial I ℂ) (hp : aeval x p = 0) (i : I) :
      aeval x (pderiv i p) = 0 := by
    have e := quotient_polynomial_chain (aeval x) (D i) p
    rw [hp,map_zero] at e
    simpa [dual,Pi.single_apply] using e.symm
  rw [algebraicIndependent_iff]
  intro p hp
  apply zero_of_stable_relations x stable (p.support.sup (fun s => ∑ i, s i) + 1) p hp
  intro s hs
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun t => ∑ i, t i) hs)

end Ericksen.AppendixJ
