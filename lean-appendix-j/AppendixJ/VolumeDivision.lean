import AppendixJ.OrdinaryVolumes

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {t : Fin m → E}

noncomputable def overlapProduct (t : I → E) (p q : J) : E :=
  ∏ j ∈ Finset.univ.erase q, chartRatio t p j

theorem overlapProduct_ne (ht : ∀ i, t i ≠ 0) (p q : J) : overlapProduct t p q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => chartRatio_nonzero ht p j

theorem shift_off_divisor (ht : ∀ i, t i ≠ 0) (p q : J) (k : ℤ)
    (s : Finset J) (hs : q ∉ s) (n : J → ℤ) :
    ∃ r : J → ℤ, r q = n q ∧
      (∏ j ∈ s, chartRatio t p j ^ k) * chartMonomial t p n = chartMonomial t p r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨n,rfl,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨r,hr,eq⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
    have ne : q ≠ j := fun e => hs (Finset.mem_insert.mpr (Or.inl e))
    rw [Finset.prod_insert hj,mul_assoc,eq,chartMonomial_step ht]
    exact ⟨_,by rw [if_neg ne,zero_add,hr],rfl⟩

variable [Algebra ℂ E]

/-- Dividing an ordinary volume by a product of the other sections
preserves the extra factor of q, including when q is infinity. -/
theorem divide_ordinary (ht : ∀ i, t i ≠ 0) {p q : J} (hp : p ≠ q) (N : ℕ)
    {u : E} (hu : u ∈ ordinaryVolumes t p) :
    u / (overlapProduct t p q) ^ N ∈ affineVolumes t q := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨n,hn,rfl⟩ := h
    obtain ⟨r,hr,eq⟩ := shift_off_divisor ht p q (-(N:ℤ)) (Finset.univ.erase q)
      (by simp) n
    refine Submodule.subset_span ⟨p,hp.symm,r,hr.symm ▸ hn q,?_⟩
    rw [← eq,div_eq_inv_mul,overlapProduct,← Finset.prod_pow,← Finset.prod_inv_distrib]
    simp only [zpow_neg,zpow_natCast]
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_div_assoc]; exact Submodule.smul_mem _ c hx

theorem overlap_ordinary (ht : ∀ i, t i ≠ 0) {p q : J} (hp : p ≠ q) (N : ℕ)
    {u : E} (hu : (overlapProduct t p q) ^ N * u ∈ ordinaryVolumes t p) :
    u ∈ affineVolumes t q := by
  have h := divide_ordinary ht hp N hu
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero N (overlapProduct_ne ht p q))] at h

end Ericksen.AppendixJ
