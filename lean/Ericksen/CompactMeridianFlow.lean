import Ericksen.SmoothFlowJets
import Ericksen.MeridianCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cutoff agrees with the given field on the meridian image.
Uniqueness of actual trajectories and continuity preserve its closure. -/
theorem cutoff_flow_preserves_meridian (Ξ : OrbitPlane → E) (V : E → E) (b : Fin 2)
    (sm : DifferentiableOn ℝ Ξ {y | 0 < y 0})
    (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField b y) = V (Ξ y))
    (W : CompactFieldCutoff (closure (Ξ '' {y | 0 < y 0})) V) :
    ∀ t, MapsTo (fun x => cutoffFlow W (t,x)) (closure (Ξ '' {y | 0 < y 0})) (closure (Ξ '' {y | 0 < y 0})) := by
  apply normalized_flow_preserves_closure Ξ W.field b (W.smooth.of_le (by simp)) sm
  · intro y hy
    exact (push y hy).trans ((W.agrees _ (subset_closure ⟨y,hy,rfl⟩)).self_of_nhds).symm
  · exact fun x _ => cutoff_flow_zero W x
  · exact fun x _ t => cutoff_flow_time_derivative W t x
  · exact fun t => ((cutoff_flow_continuous W).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- At a fixed time every sufficiently nearby ambient start obeys the
original ODE there, including starts outside the meridian closure. -/
theorem cutoff_original_ode_germ {K : Set E} {V : E → E} (W : CompactFieldCutoff K V)
    (t : ℝ) (x : E) (inside : cutoffFlow W (t,x) ∈ K) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => cutoffFlow W (s,y)) (V (cutoffFlow W (t,y))) t := by
  have ct : Continuous (fun y => cutoffFlow W (t,y)) :=
    (cutoff_flow_continuous W).comp (continuous_const.prodMk continuous_id)
  filter_upwards [ct.continuousAt (W.agrees _ inside)] with y hy
  rw [← hy]
  exact cutoff_flow_time_derivative W t y

/-- All ambient C² flow germs required in §H.7.3, for either meridian
direction, from compactness and the differential pushforward alone. -/
theorem compact_meridian_ambient_flow [FiniteDimensional ℝ E] (Ξ : OrbitPlane → E) (V : E → E) (b : Fin 2)
    (compact : IsCompact (closure (Ξ '' {y | 0 < y 0}))) (reg : ContDiff ℝ ∞ V)
    (sm : DifferentiableOn ℝ Ξ {y | 0 < y 0})
    (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField b y) = V (Ξ y)) :
    Nonempty (MeridianAmbientFlow (closure (Ξ '' {y | 0 < y 0})) V) := by
  obtain ⟨W⟩ := exists_compact_field_cutoff _ V compact reg
  have inside := cutoff_flow_preserves_meridian Ξ V b sm push W
  exact ⟨⟨cutoffFlow W,fun _ _ _ => (cutoff_flow_smooth W).contDiffAt,
    fun _ _ => Eventually.of_forall (cutoff_flow_zero W),
    fun t _ _ => Eventually.of_forall (cutoff_flow_inverse W t),
    fun t x hx => cutoff_original_ode_germ W t x (inside t hx)⟩⟩

end
end Ericksen.Plane
