import Ericksen.UnitPathPrimitive
namespace Ericksen.OneTwist
open Set Filter Topology Metric
noncomputable section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A neighborhood of the mark contains each entire sufficiently short
straight segment, uniformly up to both endpoints of the time interval. -/
theorem net_segment_near {z : D} {P : D → Prop} (p : ∀ᶠ x in 𝓝 z,P x) :
    ∀ᶠ h in 𝓝 (0:D),∀ t : unitInterval,P (z+(t:ℝ) • h) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp p
  filter_upwards [Metric.ball_mem_nhds (0:D) hr] with h hh
  intro t; apply sub
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (by simpa using hh)

/-- The change of a scalar reading along the marked segment, with values
in the Banach space of continuous paths. Only the continuous germ is used. -/
def netMarkedPath (f : D → ℝ) (z h : D) : NetPath := by
  classical
  exact if c : Continuous (fun t : unitInterval=>f (z+(t:ℝ) • h)-f z) then
    ⟨_,c⟩ else 0

/-- Every sufficiently short path recovers the actual scalar readings. -/
theorem net_marked_path_eq {f : D → ℝ} {z : D} (reg : ∀ᶠ x in 𝓝 z,ContinuousAt f x) :
    ∀ᶠ h in 𝓝 (0:D),∀ t : unitInterval,netMarkedPath f z h t=f (z+(t:ℝ) • h)-f z := by
  filter_upwards [net_segment_near reg] with h good
  have route : Continuous (fun t : unitInterval=>z+(t:ℝ) • h) := by fun_prop
  have ct : Continuous (fun t : unitInterval=>f (z+(t:ℝ) • h)-f z) :=
    continuous_iff_continuousAt.mpr fun t=>((good t).comp (f:=fun u : unitInterval=>z+(u:ℝ) • h) route.continuousAt).sub continuousAt_const
  simp only [netMarkedPath,dif_pos ct,ContinuousMap.coe_mk,implies_true]

/-- Shrinking the segment drives its whole marked reading uniformly to zero. -/
theorem net_marked_path_tendsto {f : D → ℝ} {z : D} (reg : ∀ᶠ x in 𝓝 z,ContinuousAt f x) :
    Tendsto (netMarkedPath f z) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have small : ∀ᶠ y in 𝓝 z,dist (f y) (f z)<ε :=
    reg.self_of_nhds.tendsto.eventually (Metric.ball_mem_nhds _ he)
  filter_upwards [net_segment_near small,net_marked_path_eq reg] with h good eq
  rw [dist_zero_right,ContinuousMap.norm_lt_iff _ he]
  intro t
  rw [eq t]
  exact good t
end
end Ericksen.OneTwist
