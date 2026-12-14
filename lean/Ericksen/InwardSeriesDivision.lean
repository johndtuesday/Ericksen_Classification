import Ericksen.InwardBlowdownSeries
import Ericksen.InwardTaylorSupport

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset Filter Topology Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Evaluation of the original row in the scaled axial variable s. -/
def inwardScaledRow (u : ℕ → ℕ → E) (n : ℕ) (s : ℝ) : E := ∑' k : ℕ,s^k • u n k

omit [CompleteSpace E] in
theorem inward_row_finite {u : ℕ → ℕ → E} (supp : ∀ n k,n≤k → u n k=0) (n : ℕ) (s : ℝ) :
    inwardScaledRow u n s=∑ k ∈ range n,s^k • u n k := by
  apply tsum_eq_sum; intro k hk
  rw [supp n k (not_lt.mp (fun lt => hk (mem_range.mpr lt))),smul_zero]

/-- Exact substitution of each row before any infinite summation. -/
theorem inward_row_substitution {u : ℕ → ℕ → E} (supp : ∀ n k,n≤k → u n k=0)
    (n : ℕ) (r s : ℝ) :
    r^(n+1) • inwardScaledRow u (n+1) s = r • (inwardQuotientSeries u n (fun _ => (r,r*s))) := by
  rw [inward_row_finite supp,inward_quotient_diagonal,Finset.smul_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro k hk
  have exp : k+(n-k)=n := by have := mem_range.mp hk; omega
  simp only [smul_smul,mul_pow,pow_succ]
  congr 1
  calc
    _ = r*(r^k*r^(n-k))*s^k := by rw [←pow_add,exp]; ring
    _ = _ := by ring

/-- The sum of the scaled Taylor expansion is r times one analytic function
of the physical radius and label offset, everywhere both descriptions converge. -/
theorem inward_divided_sum {u : ℕ → ℕ → E} (supp : ∀ n k,n≤k → u n k=0)
    {r s : ℝ} {x : E} (series : HasSum (fun n : ℕ => r^n • inwardScaledRow u n s) x)
    (inside : (r,r*s)∈EMetric.ball (0:ℝ×ℝ) (inwardQuotientSeries u).radius) :
    x=r • (inwardQuotientSeries u).sum (r,r*s) := by
  have q := ((inwardQuotientSeries u).hasSum inside).const_smul r
  have shifted := (hasSum_nat_add_iff' 1).mpr series
  have base : inwardScaledRow u 0 s=0 := by simp [inward_row_finite supp]
  have hs : HasSum (fun n : ℕ => r • (inwardQuotientSeries u n fun _ => (r,r*s))) x := by
    simpa only [sum_range_one,pow_zero,one_smul,base,sub_zero,inward_row_substitution supp] using shifted
  exact hs.unique q

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A geometric majorant C A^n D^k on a scaled bidisk gives the single-index
bound needed for the divided series on a fixed physical bidisk. -/
theorem inward_product_majorant {u : ℕ → ℕ → E} {C A D : ℝ} (hc : 0≤C) (ha : 0<A) (hd : 0<D)
    (bound : ∀ n k,‖u n k‖≤C*A^n*D^k) : ∃ K : ℝ,0<K ∧ ∀ n k,k<n → ‖u n k‖≤C*K^n := by
  refine ⟨A*max 1 D,mul_pos ha (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),?_⟩
  intro n k hk
  apply (bound n k).trans
  rw [mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ hd.le (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hk.le)

end
end Ericksen.Plane.CylinderModes
