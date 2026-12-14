import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Filter Set Metric
open scoped Topology

/-- The normal estimate in J.S5. The parameter and transverse displacement vary jointly.
Continuity is only needed over the central unit sphere; the remainder need only be
controlled on the section being tested. The target can collect all residual rows. -/
theorem relative_normal_isolation
    {A E F : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : A) (Q R : A → E → F) (sectionSet : Set (A × E)) (C : ℝ)
    (regular : ∀ v ∈ sphere (0 : E) 1, ContinuousAt (Function.uncurry Q) (a, v))
    (quadratic : ∀ α (t : ℝ) v, Q α (t • v) = t ^ 2 • Q α v)
    (noDirection : ∀ v, Q a v = 0 → v = 0)
    (remainder : ∀ᶠ z : A × E in 𝓝 (a, 0), z ∈ sectionSet →
      ‖R z.1 z.2 - Q z.1 z.2‖ ≤ C * ‖z.2‖ ^ 3) :
    ∀ᶠ z : A × E in 𝓝 (a, 0), z ∈ sectionSet → R z.1 z.2 = 0 → z.2 = 0 := by
  have uniform : ∀ᶠ z : A × E in 𝓝 (a, 0),
      ∀ v ∈ sphere (0 : E) 1, C * ‖z.2‖ < ‖Q z.1 v‖ := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have unit : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
    have pos : 0 < ‖Q a v‖ := norm_pos_iff.mpr fun h => by
      simp [noDirection v h] at unit
    have input : Continuous (fun w : (A × E) × E => (w.1.1, w.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have lhs : Continuous (fun w : (A × E) × E => C * ‖w.1.2‖) :=
      continuous_const.mul (continuous_snd.comp continuous_fst).norm
    exact lhs.continuousAt.eventually_lt (((regular v hv).comp
      (x := ((a, (0 : E)), v)) input.continuousAt).norm) (by simpa using pos)
  filter_upwards [uniform, remainder] with z hz herr
  intro mem zero
  by_cases hy : z.2 = 0
  · exact hy
  exfalso
  have nr : 0 < ‖z.2‖ := norm_pos_iff.mpr hy
  let v := ‖z.2‖⁻¹ • z.2
  have unit : v ∈ sphere (0 : E) 1 := by
    simp [v, mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr nr), nr.ne']
  have rescale : ‖z.2‖ • v = z.2 := by simp [v, smul_smul, nr.ne']
  have eq : ‖Q z.1 z.2‖ = ‖z.2‖ ^ 2 * ‖Q z.1 v‖ := by
    calc
      _ = ‖Q z.1 (‖z.2‖ • v)‖ := by rw [rescale]
      _ = _ := by rw [quadratic, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have upper := herr mem
  rw [zero, zero_sub, norm_neg, eq] at upper
  have lower := mul_lt_mul_of_pos_left (hz v unit) (sq_pos_of_pos nr)
  nlinarith only [lower, upper]

end Ericksen.AppendixJ
