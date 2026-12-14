import Ericksen.LeafSliceIntegral
import Ericksen.AnalyticSegmentReadings
namespace Ericksen.OneTwist
noncomputable section
open Set Filter Topology Ericksen.Frame
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a multilinear Taylor coefficient pointwise to continuous paths.
Its operator norm is bounded by the original norm uniformly in the degree. -/
def pathTaylorLift {n : ℕ} (p : D [×n]→L[ℝ] E) : (Arc D) [×n]→L[ℝ] (Arc E) := by
  classical
  let L : MultilinearMap ℝ (fun _ : Fin n => Arc D) (Arc E) := {
    toFun := fun m => ⟨fun s => p (fun i => m i s),p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
    map_update_add' := by
      intro _ m i a b; apply ContinuousMap.ext; intro s
      have h (v : Arc D) : (fun j => Function.update m i v j s) =
          Function.update (fun j => m j s) i (v s) := by
        funext j
        by_cases e : j=i
        · subst j; simp only [Function.update_self]
        · simp only [Function.update_of_ne e]
      exact (congrArg p (h (a+b))).trans ((p.map_update_add _ _ _ _).trans
        (congrArg₂ (·+·) (congrArg p (h a).symm) (congrArg p (h b).symm)))
    map_update_smul' := by
      intro _ m i c a; apply ContinuousMap.ext; intro s
      have h (v : Arc D) : (fun j => Function.update m i v j s) =
          Function.update (fun j => m j s) i (v s) := by
        funext j
        by_cases e : j=i
        · subst j; simp only [Function.update_self]
        · simp only [Function.update_of_ne e]
      exact (congrArg p (h (c • a))).trans ((p.map_update_smul _ _ _ _).trans
        (congrArg (c • ·) (congrArg p (h a).symm))) }
  exact L.mkContinuous ‖p‖ fun m => (ContinuousMap.norm_le _ (by positivity)).mpr
    (fun s => p.le_opNorm_mul_prod_of_le (m:=fun i => m i s) (fun i => (m i).norm_coe_le_norm s))

/-- The Taylor lift on uniform paths does not increase the multilinear
operator norm, so the lifted power series retains the original radius. -/
theorem path_taylor_lift_bound {n : ℕ} (p : D [×n]→L[ℝ] E) : ‖pathTaylorLift p‖ ≤ ‖p‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m; apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s; exact p.le_opNorm_mul_prod_of_le (m:=fun i => m i s) (fun i => (m i).norm_coe_le_norm s)

/-- An analytic germ has an analytic substitution operator near the zero
displacement path. Every sufficiently short continuous path recovers the
original germ pointwise for its whole closed unit interval. -/
theorem analytic_uniform_path_reading [CompleteSpace E] {f : D → E} {p : D} (an : AnalyticAt ℝ f p) :
    ∃ R : Arc D → Arc E, AnalyticAt ℝ R 0 ∧
      ∀ᶠ h in 𝓝 (0 : Arc D),∀ s : UnitTime,R h s=f (p+h s) := by
  obtain ⟨a,r,ha⟩ := an
  let b : FormalMultilinearSeries ℝ (Arc D) (Arc E) := fun n => pathTaylorLift (a n)
  have radius : a.radius ≤ b.radius := FormalMultilinearSeries.radius_le_of_le fun n => path_taylor_lift_bound _
  refine ⟨b.sum,(b.hasFPowerSeriesOnBall (ha.r_pos.trans_le (ha.r_le.trans radius))).analyticAt,?_⟩
  filter_upwards [EMetric.ball_mem_nhds (0 : Arc D) ha.r_pos] with h hh
  intro s
  have hs : h s ∈ EMetric.ball (0:D) r := by
    change edist (h s) 0 < r
    apply lt_of_le_of_lt _ (show edist h 0 < r from hh)
    simp only [edist_dist,dist_zero_right]
    exact ENNReal.ofReal_le_ofReal (h.norm_coe_le_norm s)
  have sum := (ContinuousMap.evalCLM ℝ s (M:=E)).hasSum
    (b.hasSum (EMetric.ball_subset_ball (ha.r_le.trans radius) hh))
  exact sum.unique (ha.hasSum hs)

end
end Ericksen.OneTwist
