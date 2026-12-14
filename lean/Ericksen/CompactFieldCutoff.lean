import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Ericksen.Plane
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff NNReal

/-- A smooth extension of the field germ along a compact set, with global
speed and Lipschitz bounds. The radii and constants may depend on the set. -/
structure CompactFieldCutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (V : E → E) where
  field : E → E
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  agrees : ∀ x ∈ K, field =ᶠ[𝓝 x] V
  speed : ℝ≥0
  bound : ∀ x, ‖field x‖ ≤ speed
  rate : ℝ≥0
  lipschitz : LipschitzWith rate field

theorem exists_compact_field_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (V : E → E) (compact : IsCompact K)
    (reg : ContDiff ℝ ∞ V) : Nonempty (CompactFieldCutoff K V) := by
  obtain ⟨r,hr,inside⟩ := compact.isBounded.subset_ball_lt 0 (0 : E)
  let bump : ContDiffBump (0 : E) := ⟨r,r+1,hr,by linarith⟩
  let W := fun x => bump x • V x
  have sw : ContDiff ℝ ∞ W := bump.contDiff.smul reg
  have cw : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨c,hc⟩ := cw.exists_bound_of_continuous sw.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cw sw (by simp)
  refine ⟨⟨W,sw,cw,?_,⟨max c 0,le_max_right _ _⟩,fun x => (hc x).trans (le_max_left _ _),L,hL⟩⟩
  intro x hx
  filter_upwards [bump.eventuallyEq_one_of_mem_ball (inside hx)] with y hy
  change bump y = 1 at hy
  simp [W,hy]

end
end Ericksen.Plane
