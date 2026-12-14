import Ericksen.ProperEllipticInterior

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

open scoped NNReal ENNReal

/-- A single majorant bounds every Taylor coefficient after recentering
at every point of a smaller ball. The bound comes from the absolutely
convergent sum over the choices of shifted multilinear arguments. -/
theorem uniform_recentered_coefficients (p : FormalMultilinearSeries ℝ V V) (r : ℝ≥0)
    (small : ((r:ℝ≥0∞)+r)<p.radius) :
    ∃ C : ℝ≥0,∀ z : V,‖z‖₊≤r → ∀ k : ℕ,‖p.changeOrigin z k‖₊*r^k≤C := by
  let weight (k : ℕ) (s : Σ l : ℕ,{t : Finset (Fin (k+l)) // t.card=l}) :=
    ‖p (k+s.1)‖₊ * r^s.1
  let M:=fun k : ℕ=>(∑' s,weight k s)*r^k
  have main : Summable M := by
    simpa only [M,weight,←NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ small)).2
  have rsmall : (r:ℝ≥0∞)<p.radius := (le_self_add).trans_lt small
  refine ⟨∑' k,M k,fun z hz k=>?_⟩
  have zsmall : (‖z‖₊:ℝ≥0∞)<p.radius := (ENNReal.coe_le_coe.mpr hz).trans_lt rsmall
  have bound : ‖p.changeOrigin z k‖₊≤∑' s,weight k s :=
    (p.nnnorm_changeOrigin_le k zsmall).trans ((p.changeOriginSeries_summable_aux₂ zsmall k).tsum_le_tsum
      (fun s=>mul_le_mul_left' (pow_le_pow_left' hz s.1) _) (p.changeOriginSeries_summable_aux₂ rsmall k))
  exact (mul_le_mul_right' bound _).trans (main.le_tsum k (fun _ _=>zero_le _))

/-- Symmetrizing the n-th Taylor coefficient costs at most n! in
multilinear operator norm. This estimate is valid also at order zero. -/
theorem derivative_norm_of_series {F : V→V} {p : FormalMultilinearSeries ℝ V V}
    {x : V} {R : ℝ≥0∞} (h : HasFPowerSeriesOnBall F p x R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n F x‖≤(n.factorial:ℝ)*‖p n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),‖p n (fun i=>v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n),‖p n‖ * ∏ i,‖v i‖ := by
      apply Finset.sum_le_sum;intro σ _
      simpa only [Equiv.prod_comp σ (fun i=>‖v i‖)] using (p n).le_opNorm (fun i=>v (σ i))
    _ = _ := by simp [Fintype.card_perm,mul_assoc]

end
end Ericksen.Variable
