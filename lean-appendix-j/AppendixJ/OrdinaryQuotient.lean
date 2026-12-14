import AppendixJ.ChartParameters

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {t : Fin m → E}

variable [Algebra ℂ E]

theorem ordinary_unit (t : I → E) (p : J) :
    overlapProduct t p p ∈ ordinaryVolumes t p := by
  refine Submodule.subset_span ⟨fun _ => 0,fun _ => le_rfl,?_⟩
  simp [overlapProduct,chartMonomial,chartRatio]

theorem ordinary_multiple (ht : ∀ i, t i ≠ 0) (p : J) {a : E} (ha : a ∈ chartBase t p)
    (u : E) (hu : u ∈ ordinaryVolumes t p) : a * u ∈ ordinaryVolumes t p := by
  unfold chartBase at ha
  induction ha using Algebra.adjoin_induction generalizing u with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ordinaryVolumes_ratio ht p (p.succAbove i) hu
  | algebraMap c =>
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hu
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ (hx u hu) (hy u hu)
  | mul x y _ _ hx hy =>
    rw [mul_assoc]
    exact hx _ (hy _ hu)

theorem ordinary_monomial_quotient (ht : ∀ i, t i ≠ 0) (p : J) (n : J → ℤ)
    (hn : ∀ i, 0 ≤ n i) : chartMonomial t p n / overlapProduct t p p ∈ chartBase t p := by
  rw [chartMonomial,overlapProduct,← Finset.prod_div_distrib]
  apply Subalgebra.prod_mem
  intro i _
  change chartRatio t p i ^ (n i + 1) / chartRatio t p i ∈ _
  rw [zpow_add_one₀ (chartRatio_nonzero ht p i),mul_div_cancel_right₀ _ (chartRatio_nonzero ht p i),
    ← Int.toNat_of_nonneg (hn i),zpow_natCast]
  exact Subalgebra.pow_mem _ (chartRatio_mem ht p i) _

/-- Passing from the logarithmic basis to the affine one divides out
the product of the m chart variables, up to orientation. -/
theorem ordinary_iff_quotient (ht : ∀ i, t i ≠ 0) (p : J) (u : E) :
    u ∈ ordinaryVolumes t p ↔ u / overlapProduct t p p ∈ chartBase t p := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,hn,rfl⟩ := hx
      exact ordinary_monomial_quotient ht p n hn
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hx _
  · intro h
    have hm := ordinary_multiple ht p h _ (ordinary_unit t p)
    rwa [div_mul_cancel₀ _ (overlapProduct_ne ht p p)] at hm

end Ericksen.AppendixJ
