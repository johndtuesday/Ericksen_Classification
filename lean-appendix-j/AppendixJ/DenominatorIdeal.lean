import AppendixJ.HomogeneousDenominators

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} (G : GenericSlice K Z)

/-- Evaluation of the weight n part of the cone ring in the normalization. -/
noncomputable def gradeImage (n : ℕ) : Submodule ℂ K :=
  (weightedHomogeneousSubmodule ℂ cylinderWeight n).map G.φ.toLinearMap

theorem gradeImage_mem {n : ℕ} {p : P} (hp : IsWeightedHomogeneous cylinderWeight p n) :
    G.φ p ∈ gradeImage G n := ⟨p,hp,rfl⟩

theorem gradeImage_one (n : ℕ) : (1 : K) ∈ gradeImage G n := by
  have h : IsWeightedHomogeneous cylinderWeight ((X G.p : P)^n) n := by
    simpa [G.point.weight] using (isWeightedHomogeneous_X ℂ cylinderWeight G.p).pow n
  simpa [show G.φ (X G.p) = 1 from G.point.one] using gradeImage_mem G h

theorem gradeImage_finite (n : ℕ) : (gradeImage G n).FG := by
  apply Submodule.FG.map
  have pos : ∀ i, cylinderWeight i ≠ 0 := by intro i; fin_cases i <;> decide
  have fin : {s : Fin 17 →₀ ℕ | Finsupp.weight cylinderWeight s = n}.Finite :=
    (Finsupp.finite_of_nat_weight_le cylinderWeight pos n).subset
      (fun _ e => le_of_eq e)
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported,Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (fin.image _)

/-- The homogeneous numerator and denominator remain interchangeable
after multiplication by an arbitrary polynomial and extraction of one grade. -/
theorem same_grade_product {a : K} {d : P} (hd : d ∈ homogeneousDenominators G a)
    (r : P) (n : ℕ) :
    a * G.φ (weightedHomogeneousComponent cylinderWeight n (r*d)) ∈ gradeImage G n := by
  obtain ⟨k,b,hk,hb,eq⟩ := hd
  have decomp := sum_weightedHomogeneousComponent cylinderWeight r
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) r)] at decomp
  rw [← decomp,Finset.sum_mul,map_sum,map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := cylinderWeight) i r
  by_cases e : n = i+k
  · subst n
    rw [(h.mul hk).weightedHomogeneousComponent_same,map_mul,mul_left_comm,eq,← map_mul]
    exact gradeImage_mem G (h.mul hb)
  · rw [(h.mul hk).weightedHomogeneousComponent_ne _ e,map_zero,mul_zero]
    exact Submodule.zero_mem _

/-- The homogeneous denominator test extends to its ideal. -/
theorem grade_of_denominator_ideal {a : K} {p : P}
    (hp : p ∈ Ideal.span (homogeneousDenominators G a)) (n : ℕ) (r : P) :
    a * G.φ (weightedHomogeneousComponent cylinderWeight n (r*p)) ∈ gradeImage G n := by
  induction hp using Submodule.span_induction generalizing r with
  | mem d h => exact same_grade_product G h r n
  | zero => simp
  | add d e _ _ hd he =>
    rw [mul_add,map_add,map_add,mul_add]
    exact (gradeImage G n).add_mem (hd r) (he r)
  | smul s p _ ih =>
    rw [smul_eq_mul,← mul_assoc]
    exact ih _

/-- A sufficiently large weighted degree forces divisibility of each
monomial by at least one of the prescribed pure coordinate powers. -/
theorem large_weight_divisor (N : Fin 17 → ℕ) (s : Fin 17 →₀ ℕ)
    (large : (∑ i, N i * cylinderWeight i) < Finsupp.weight cylinderWeight s) :
    ∃ i, Finsupp.single i (N i) ≤ s := by
  by_contra! h
  apply (not_le_of_gt large)
  rw [Finsupp.weight_apply,Finsupp.sum_fintype s (fun i n => n • cylinderWeight i)
    (fun _ => zero_nsmul _)]
  apply Finset.sum_le_sum
  intro i _
  have e : s i < N i := lt_of_not_ge (fun a => h i (Finsupp.single_le_iff.mpr a))
  exact Nat.mul_le_mul_right _ e.le

theorem high_grade_in_ideal (J : Ideal P) (N : Fin 17 → ℕ) (powers : ∀ i, X i ^ N i ∈ J)
    {n : ℕ} (large : (∑ i, N i * cylinderWeight i) < n) {f : P}
    (h : IsWeightedHomogeneous cylinderWeight f n) : f ∈ J := by
  rw [f.as_sum]
  apply Ideal.sum_mem
  intro s hs
  obtain ⟨i,hi⟩ := large_weight_divisor N s (by rwa [h (mem_support_iff.mp hs)])
  have prod : monomial (s - Finsupp.single i (N i)) (coeff s f) * X i ^ N i ∈ J :=
    J.mul_mem_left _ (powers i)
  rwa [← monomial_add_single,tsub_add_cancel_of_le hi] at prod

end Ericksen.AppendixJ
