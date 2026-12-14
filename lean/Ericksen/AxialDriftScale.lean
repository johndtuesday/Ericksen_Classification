import Ericksen.PhysicalAxialRigidity
import Mathlib.Analysis.Analytic.Uniqueness

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology
variable {D E X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The label increment r²t produces precisely the fast displacement t v. -/
theorem affine_exterior_drift (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b v : Y) (k t : ℝ) {r : ℝ} (hr : r≠0) :
    stableExteriorRay Q a (b+(k+r^2*t) • v) r =
      stableExteriorRay Q a (b+k • v) r + t • ((0:X),v) := by
  apply Prod.ext
  · simp [stableExteriorRay]
  · simp [stableExteriorRay,add_smul,smul_add,smul_smul,hr]
    module

/-- One interval in the scaled label stays inside any prescribed parameter
neighborhood, simultaneously for every sufficiently large radius. -/
theorem drift_uniform_window {u : ℝ → D} (lim : Tendsto u atTop (𝓝 0)) (v : D)
    {U : Set D} (hu : U∈𝓝 0) :
    ∃ δ : ℝ,0<δ ∧ (∀ t∈Ioo (-δ) δ,t • v∈U) ∧
      ∀ᶠ r in atTop,∀ t∈Ioo (-δ) δ,u r+t • v∈U := by
  obtain ⟨ε,pos,inc⟩ := Metric.mem_nhds_iff.mp hu
  have half := half_pos pos
  have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).smul_const v
  obtain ⟨δ,dp,win⟩ := Metric.mem_nhds_iff.mp (h (Metric.ball_mem_nhds 0 half))
  have norm t (ht : t∈Ioo (-δ) δ) : ‖t • v‖<ε/2 := by
    have hb : t∈Metric.ball (0:ℝ) δ := by simpa [Real.dist_eq,abs_lt] using ht
    simpa only [Set.mem_preimage,Metric.mem_ball,dist_zero_right] using win hb
  refine ⟨δ,dp,(fun t ht => inc (by simpa using (norm t ht).trans (half_lt_self pos))),?_⟩
  filter_upwards [lim.eventually_mem (Metric.ball_mem_nhds 0 half)] with r hr
  intro t ht
  apply inc; rw [Metric.mem_ball,dist_zero_right]
  have h₁ : ‖u r‖<ε/2 := by simpa using hr
  exact (norm_add_le _ _).trans_lt (by linarith [norm t ht])

/-- Continue a central label germ on a fixed scaled interval using analyticity
of the actual label line and of the stable chart along its parameter segment. -/
theorem drift_analytic_continuation [CompleteSpace E] {H : D → E} (ana : AnalyticAt ℝ H 0) {u : ℝ → D}
    (lim : Tendsto u atTop (𝓝 0)) (v : D) (k : ℝ) (z : ℝ → ℝ → E)
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (germ : ∀ᶠ r in atTop,∀ᶠ t in 𝓝 0,z (k+r^2*t) r=H (u r+t • v)) :
    ∃ δ : ℝ,0<δ ∧ (∀ t∈Ioo (-δ) δ,AnalyticAt ℝ H (t • v)) ∧
      ∀ᶠ r in atTop,∀ t∈Ioo (-δ) δ,z (k+r^2*t) r=H (u r+t • v) ∧ AnalyticAt ℝ H (u r+t • v) := by
  obtain ⟨δ,dp,small,tail⟩ := drift_uniform_window lim v ana.eventually_analyticAt
  refine ⟨δ,dp,small,?_⟩
  filter_upwards [labels,germ,tail] with r az eq inChart
  have affine (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => k+r^2*s) t :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have drift (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => u r+s • v) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have f : AnalyticOnNhd ℝ (fun s : ℝ => z (k+r^2*s) r) (Ioo (-δ) δ) := fun s _ => (az _).comp (affine s)
  have g : AnalyticOnNhd ℝ (fun s : ℝ => H (u r+s • v)) (Ioo (-δ) δ) := fun s hs => (inChart s hs).comp (f:=fun t : ℝ => u r+t • v) (drift s)
  have extn := f.eqOn_of_preconnected_of_eventuallyEq g isPreconnected_Ioo (show 0∈Ioo (-δ) δ from ⟨neg_neg_of_pos dp,dp⟩) eq
  exact fun t ht => ⟨extn ht,inChart t ht⟩
end
end Ericksen.Plane.CylinderModes
