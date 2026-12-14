import AppendixJ.LaurentSeparation

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ

variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)

/-- Exponents of a monomial multiplying an ordinary coordinate volume
in the p-chart, after division by logarithmic volume. The extra one
in each affine coordinate accounts for its differential. -/
def homogeneousPower (p : J) (n : J → ℤ) (i : J) : ℤ :=
  if i = p then -(∑ j ∈ Finset.univ.erase p, (n j + 1)) else n i + 1

theorem homogeneousPower_sum (p : J) (n : J → ℤ) : ∑ i, homogeneousPower p n i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have same : ∑ i ∈ Finset.univ.erase p, homogeneousPower p n i =
      ∑ i ∈ Finset.univ.erase p, (n i + 1) := by
    exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
  rw [same,homogeneousPower,if_pos rfl,neg_add_cancel]

/-- If q is zero, its exponent is recovered from all the others by
homogeneity. Thus the omitted divisor at infinity is covered too. -/
theorem homogeneousPower_nonconstant {p q : J} (hp : q ≠ p) {n : J → ℤ} (hn : 0 ≤ n q) :
    (fun i : I => homogeneousPower p n i.succ) ≠ 0 := by
  intro h
  have pos : 0 < homogeneousPower p n q := by
    rw [homogeneousPower,if_neg hp]
    omega
  have vanish (i : I) : homogeneousPower p n i.succ = 0 := congrFun h i
  by_cases hq : q = 0
  · subst q
    have e := homogeneousPower_sum p n
    rw [Fin.sum_univ_succ] at e
    simp only [vanish,Finset.sum_const_zero,add_zero] at e
    exact pos.ne' e
  · have e := vanish (q.pred hq)
    rw [Fin.succ_pred] at e
    exact pos.ne' e

noncomputable def torusCoordinate (t : I → E) : J → E := Fin.cons 1 t

noncomputable def chartMonomial (t : I → E) (p : J) (n : J → ℤ) : E :=
  ∏ j ∈ Finset.univ.erase p, (torusCoordinate t j / torusCoordinate t p) ^ (n j + 1)

theorem zpow_sum_finite {a : E} (ha : a ≠ 0) (f : J → ℤ) (s : Finset J) :
    ∏ j ∈ s, a ^ f j = a ^ (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add₀ ha]

theorem chartMonomial_value {t : I → E} (ht : ∀ i, t i ≠ 0) (p : J) (n : J → ℤ) :
    chartMonomial t p n = laurentValue t (fun i => homogeneousPower p n i.succ) := by
  let r := torusCoordinate t
  have nz : r p ≠ 0 := by
    cases p using Fin.cases with
    | zero => exact one_ne_zero
    | succ i => exact ht i
  have e : (∏ j ∈ Finset.univ.erase p, r j ^ homogeneousPower p n j) =
      ∏ j ∈ Finset.univ.erase p, r j ^ (n j + 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [homogeneousPower,if_neg (Finset.mem_erase.mp hj).1]
  calc
    _ = ∏ j, r j ^ homogeneousPower p n j := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p),e,homogeneousPower,if_pos rfl,zpow_neg]
      simp only [chartMonomial,div_zpow,Finset.prod_div_distrib]
      rw [zpow_sum_finite nz (fun j => n j + 1),div_eq_mul_inv]
    _ = _ := by
      rw [Fin.prod_univ_succ]
      simp [r,torusCoordinate,laurentValue]

variable [Algebra ℂ E]

/-- Sections on the complement of all coordinate hyperplanes except
q, expressed relative to logarithmic volume in the torus. -/
def affineVolumes (t : I → E) (q : J) : Submodule ℂ E :=
  Submodule.span ℂ {u | ∃ p : J, q ≠ p ∧ ∃ n : J → ℤ, 0 ≤ n q ∧ u = chartMonomial t p n}

theorem affineVolumes_le {t : I → E} (ht : AlgebraicIndependent ℂ t) (q : J) :
    affineVolumes t q ≤ awayFromConstant t := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨p,hp,n,hn,rfl⟩
  exact Submodule.subset_span ⟨⟨_,homogeneousPower_nonconstant hp hn⟩,
    (chartMonomial_value ht.ne_zero p n).symm⟩

end Ericksen.AppendixJ
