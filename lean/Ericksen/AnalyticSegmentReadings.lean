import Ericksen.MarkedStatePaths
import Mathlib.Analysis.Analytic.Constructions
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A homogeneous degree n scalar Taylor coefficient acquires the time
factor tⁿ when evaluated along a displacement segment. -/
def netTimePower (n : ℕ) : ℝ →L[ℝ] NetPath :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ⟨fun t=>(t:ℝ)^n,continuous_subtype_val.pow n⟩

/-- The operator taking a coefficient to its time polynomial has norm at most
one, independently of its degree. -/
theorem net_time_power_bound (n : ℕ) : ‖netTimePower n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a; rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖a*(t.val)^n‖≤‖a‖
  rw [norm_mul,Real.norm_eq_abs (t.val^n),abs_of_nonneg (pow_nonneg t.property.1 _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ t.property.1 t.property.2)

/-- An analytic scalar germ has a joint analytic reading on the entire
displacement segment, valued in the uniform-norm path algebra. Each input
is the unscaled displacement and one neighborhood works for all times. -/
theorem analytic_segment_reading {a : D→ℝ} {z : D} (ha : AnalyticAt ℝ a z) :
    ∃ A : D→NetPath,AnalyticAt ℝ A 0 ∧ ∀ᶠ h in 𝓝 0,∀ t : unitInterval,A h t=a (z+(t:ℝ) • h) := by
  obtain ⟨p,r,hp⟩:=ha
  let q : FormalMultilinearSeries ℝ D NetPath := fun n=>(netTimePower n).compContinuousMultilinearMap (p n)
  have radius : p.radius≤q.radius := FormalMultilinearSeries.radius_le_of_le fun n=>
    ((netTimePower n).norm_compContinuousMultilinearMap_le (p n)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (net_time_power_bound n))
  have seg := net_segment_near (z:=(0:D)) (P:=fun u=>u∈EMetric.ball (0:D) r)
    (EMetric.ball_mem_nhds _ hp.r_pos)
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans radius))).analyticAt,?_⟩
  filter_upwards [seg,EMetric.ball_mem_nhds (0:D) hp.r_pos] with h good hh
  intro t
  have hq := q.hasSum (EMetric.ball_subset_ball (hp.r_le.trans radius) hh)
  have left := (ContinuousMap.evalCLM ℝ t (M:=ℝ)).hasSum hq
  have right := hp.hasSum (by simpa using good t)
  apply left.unique
  convert right using 1
  funext n
  change (p n (fun _=>h))*(t.val)^n=p n (fun _=>t.val • h)
  rw [(p n).map_smul_univ (fun _=>t.val) (fun _=>h)]
  simp [mul_comm]
end
end Ericksen.OneTwist
