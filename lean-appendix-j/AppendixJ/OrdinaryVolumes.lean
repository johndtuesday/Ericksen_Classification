import AppendixJ.LaurentCharts

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {t : Fin m → E}

noncomputable def chartRatio (t : I → E) (p j : J) : E :=
  torusCoordinate t j / torusCoordinate t p

theorem torusCoordinate_nonzero (ht : ∀ i, t i ≠ 0) (p : J) : torusCoordinate t p ≠ 0 := by
  cases p using Fin.cases with
  | zero => exact one_ne_zero
  | succ i => exact ht i

theorem chartRatio_nonzero (ht : ∀ i, t i ≠ 0) (p j : J) : chartRatio t p j ≠ 0 :=
  div_ne_zero (torusCoordinate_nonzero ht j) (torusCoordinate_nonzero ht p)

theorem chartRatio_self (ht : ∀ i, t i ≠ 0) (p : J) : chartRatio t p p = 1 :=
  div_self (torusCoordinate_nonzero ht p)

/-- Increment one affine exponent. The pivot has constant ratio one. -/
theorem chartMonomial_step (ht : ∀ i, t i ≠ 0) (p j : J) (n : J → ℤ) (k : ℤ) :
    chartRatio t p j ^ k * chartMonomial t p n =
      chartMonomial t p (fun i => (if i = j then k else 0) + n i) := by
  by_cases e : j = p
  · subst j
    rw [chartRatio_self ht,one_zpow,one_mul,chartMonomial,chartMonomial]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.mem_erase.mp hi).1,zero_add]
  have h : j ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩
  have eq : chartRatio t p j ^ k =
      ∏ i ∈ Finset.univ.erase p, chartRatio t p i ^ (if i = j then k else 0 : ℤ) := by
    rw [Finset.prod_eq_single_of_mem j h,if_pos rfl]
    intro i _ ij
    rw [if_neg ij,zpow_zero]
  rw [eq,chartMonomial,chartMonomial,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_assoc]
  exact (zpow_add₀ (chartRatio_nonzero ht p i) _ _).symm

variable [Algebra ℂ E]

/-- Polynomial multiples of the ordinary volume of the entire p-chart,
written in the logarithmic basis. Every affine exponent is positive. -/
def ordinaryVolumes (t : I → E) (p : J) : Submodule ℂ E :=
  Submodule.span ℂ {u | ∃ n : J → ℤ, (∀ i, 0 ≤ n i) ∧ u = chartMonomial t p n}

theorem ordinaryVolumes_ratio (ht : ∀ i, t i ≠ 0) (p j : J) {u : E}
    (hu : u ∈ ordinaryVolumes t p) : chartRatio t p j * u ∈ ordinaryVolumes t p := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨n,hn,rfl⟩ := h
    refine Submodule.subset_span ⟨_,?_,(by simpa using chartMonomial_step ht p j n 1 :
      chartRatio t p j * chartMonomial t p n =
      chartMonomial t p (fun i => (if i = j then 1 else 0) + n i))⟩
    intro i
    exact add_nonneg (by split <;> simp) (hn i)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

end Ericksen.AppendixJ
