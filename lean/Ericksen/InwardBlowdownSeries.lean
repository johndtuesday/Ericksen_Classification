import Ericksen.OutwardMeridianCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset Filter Topology Set
open scoped NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The monomial w^k r^(n-k) times a vector, represented at homogeneous degree n. -/
def inwardMonomial (n k : ℕ) (v : E) : (ℝ×ℝ) [×n]→L[ℝ] E :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) v).compContinuousLinearMap
    (fun i => if i.val<k then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem inward_monomial_norm (n k : ℕ) (v : E) : ‖inwardMonomial n k v‖≤‖v‖ := by
  let p := ContinuousMultilinearMap.mkPiRing ℝ (Fin n) v
  apply (p.norm_compContinuousLinearMap_le _).trans
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  split_ifs
  · exact ContinuousLinearMap.norm_snd_le .. 
  · exact ContinuousLinearMap.norm_fst_le .. 

theorem inward_monomial_value (n k : ℕ) (hk : k≤n) (v : E) (r w : ℝ) :
    inwardMonomial n k v (fun _ => (r,w))=(w^k*r^(n-k)) • v := by
  simp only [inwardMonomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.mkPiRing_apply]
  congr 1
  have calcProd (m : ℕ) : (∏ i : Fin (k+m), (if i.val<k then ContinuousLinearMap.snd ℝ ℝ ℝ else
      ContinuousLinearMap.fst ℝ ℝ ℝ) (r,w))=w^k*r^m := by
    rw [Fin.prod_univ_add]
    simp [Fin.castAdd,Fin.natAdd,Fin.isLt]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa using calcProd m

/-- Taylor series of the quotient after the substitution w=r*s and division by r. -/
def inwardQuotientSeries (u : ℕ → ℕ → E) : FormalMultilinearSeries ℝ (ℝ×ℝ) E :=
  fun n => ∑ k ∈ range (n+1),inwardMonomial n k (u (n+1) k)

theorem inward_quotient_diagonal (u : ℕ → ℕ → E) (n : ℕ) (r w : ℝ) :
    inwardQuotientSeries u n (fun _ => (r,w))=∑ k ∈ range (n+1),(w^k*r^(n-k)) • u (n+1) k := by
  simp only [inwardQuotientSeries,ContinuousMultilinearMap.sum_apply]
  exact sum_congr rfl fun k hk => inward_monomial_value n k (by have := mem_range.mp hk; omega) _ r w

/-- A geometric bound for the original scaled coefficients gives a positive
radius for a jointly analytic quotient in the physical radius and label. -/
theorem inward_quotient_radius {u : ℕ → ℕ → E} {C K : ℝ} (hc : 0≤C) (kp : 0<K)
    (bd : ∀ n k,k<n → ‖u n k‖≤C*K^n) : 0<(inwardQuotientSeries u).radius := by
  let d : ℝ≥0 := ⟨(2*K)⁻¹,by positivity⟩
  have dp : 0<(d:ℝ≥0∞) := by exact_mod_cast (show 0<(d:ℝ) by dsimp [d]; positivity)
  apply dp.trans_le ((inwardQuotientSeries u).le_radius_of_bound (C*K) (r:=d) _)
  intro n
  have count : (n:ℝ)+1≤(2:ℝ)^n := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n))
  have row : ‖inwardQuotientSeries u n‖≤(n+1:ℕ)*(C*K^(n+1)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ range (n+1),C*K^(n+1) := sum_le_sum fun k hk => (inward_monomial_norm _ _ _).trans (bd _ _ (mem_range.mp hk))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ((2:ℝ)^n*(C*K^(n+1)))*((2*K)⁻¹)^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact row.trans (mul_le_mul_of_nonneg_right (by simpa using count) (by positivity))
    _ = C*K := by rw [pow_succ,inv_pow,mul_pow]; field_simp; ring

end
end Ericksen.Plane.CylinderModes
