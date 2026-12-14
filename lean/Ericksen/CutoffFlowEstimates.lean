import Ericksen.GlobalCutoffFlow
import Ericksen.MeridianFlowInvariance

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {V : E → E}

theorem cutoff_flow_add (W : CompactFieldCutoff K V) (s t : ℝ) (x : E) :
    cutoffFlow W (s+t,x) = cutoffFlow W (s,cutoffFlow W (t,x)) := by
  apply congrFun (complete_curves_agree W.field (W.smooth.of_le (by simp))
    (fun a => cutoffFlow W (a+t,x)) (fun a => cutoffFlow W (a,cutoffFlow W (t,x))) ?_ ?_ ?_) s
  · intro a
    simpa using (cutoff_flow_time_derivative W (a+t) x).scomp a ((hasDerivAt_id a).add_const t)
  · exact fun a => cutoff_flow_time_derivative W a _
  · simp [cutoff_flow_zero]

theorem cutoff_flow_inverse (W : CompactFieldCutoff K V) (t : ℝ) (x : E) :
    cutoffFlow W (-t,cutoffFlow W (t,x)) = x := by
  rw [← cutoff_flow_add,neg_add_cancel,cutoff_flow_zero]

theorem cutoff_flow_time_lipschitz (W : CompactFieldCutoff K V) (x : E) :
    LipschitzWith W.speed (fun t => cutoffFlow W (t,x)) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (cutoff_flow_time_derivative W t x).differentiableAt)
  intro t
  rw [(cutoff_flow_time_derivative W t x).deriv]
  exact W.bound _

omit [CompleteSpace E] in
private theorem forward_estimate (F : E → E) {L : ℝ≥0} (lip : LipschitzWith L F)
    (f g : ℝ → E) (df : ∀ t, HasDerivAt f (F (f t)) t) (dg : ∀ t, HasDerivAt g (F (g t)) t)
    (t : ℝ) (ht : 0 ≤ t) : dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (L*t) := by
  simpa only [sub_zero] using dist_le_of_trajectories_ODE (v := fun _ => F) (fun _ => lip)
    (fun u _ => (df u).continuousAt.continuousWithinAt) (fun u _ => (df u).hasDerivWithinAt)
    (fun u _ => (dg u).continuousAt.continuousWithinAt) (fun u _ => (dg u).hasDerivWithinAt)
    (le_refl (dist (f 0) (g 0))) t (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)

/-- Exponential spatial stability holds at positive and negative times. -/
theorem cutoff_flow_spatial_estimate (W : CompactFieldCutoff K V) (t : ℝ) (x y : E) :
    dist (cutoffFlow W (t,x)) (cutoffFlow W (t,y)) ≤ dist x y * Real.exp (W.rate * |t|) := by
  by_cases ht : 0 ≤ t
  · simpa only [cutoff_flow_zero,abs_of_nonneg ht] using forward_estimate W.field W.lipschitz
      _ _ (fun a => cutoff_flow_time_derivative W a x) (fun a => cutoff_flow_time_derivative W a y) t ht
  · have rev (z : E) (a : ℝ) : HasDerivAt (fun u => cutoffFlow W (-u,z)) (-(W.field (cutoffFlow W (-a,z)))) a := by
      simpa [Function.comp_def] using (cutoff_flow_time_derivative W (-a) z).scomp a (hasDerivAt_id a).neg
    have lip : LipschitzWith W.rate (fun z => -W.field z) := LipschitzWith.of_dist_le_mul
      (fun a b => by simpa only [dist_neg_neg] using W.lipschitz.dist_le_mul a b)
    simpa only [neg_neg,neg_zero,cutoff_flow_zero,abs_of_neg (lt_of_not_ge ht)] using
      forward_estimate _ lip _ _ (rev x) (rev y) (-t) (by linarith)

theorem cutoff_flow_continuous (W : CompactFieldCutoff K V) : Continuous (cutoffFlow W) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have bound (p : ℝ × E) : dist (cutoffFlow W p) (cutoffFlow W (t,x)) ≤
      W.speed * dist p.1 t + dist p.2 x * Real.exp (W.rate * |t|) :=
    (dist_triangle _ (cutoffFlow W (t,p.2)) _).trans (add_le_add
      ((cutoff_flow_time_lipschitz W p.2).dist_le_mul p.1 t) (cutoff_flow_spatial_estimate W t p.2 x))
  apply squeeze_zero (fun _ => dist_nonneg) bound
  have h : Continuous (fun p : ℝ × E => (W.speed : ℝ) * dist p.1 t + dist p.2 x * Real.exp (W.rate * |t|)) := by fun_prop
  simpa using h.tendsto (t,x)

end
end Ericksen.Plane
