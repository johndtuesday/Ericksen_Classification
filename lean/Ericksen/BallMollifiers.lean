import Ericksen.LocalMassConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Pointwise
noncomputable section

/-- A single sequence of smooth nonnegative unit-mass kernels suffices for
all locally integrable real scalars on the Cartesian product. Their supports
lie in the ambient norm unit ball. Almost-everywhere convergence is with
respect to product Lebesgue measure. -/
theorem cartesian_mollifiers :
    ∃ k : ℕ → Space → ℝ,
      (∀ n, ContDiff ℝ ∞ (k n) ∧ HasCompactSupport (k n) ∧ (∀ p, 0 ≤ k n p) ∧
        (∫ p, k n p) = 1 ∧ Function.support (k n) ⊆ Metric.ball 0 1) ∧
      ∀ f : Space → ℝ, LocallyIntegrable f → ∀ᵐ p : Space,
        Tendsto (fun n => (f ⋆[lsmul ℝ ℝ, volume] k n) p) atTop (𝓝 (f p)) := by
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let rad (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : Space) := ⟨rad n/2,rad n,by positivity,by linarith [pos n]⟩
  refine ⟨fun n => (φ n).normed volume,fun n => ⟨(φ n).contDiff_normed,(φ n).hasCompactSupport_normed,
    (φ n).nonneg_normed,(φ n).integral_normed,?_⟩,?_⟩
  · rw [(φ n).support_normed_eq]
    apply Metric.ball_subset_ball
    change 1/((n:ℝ)+1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2; simp
  · intro f loc
    have lim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2*(φ n).rIn := Eventually.of_forall fun n => by dsimp [φ]; linarith
    have raw := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable lim ratio loc
    filter_upwards [raw] with p hp
    apply hp.congr
    intro n
    rw [convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _

/-- Convolution preserves the limiting mass on a translated ball for every
nonnegative locally integrable energy density. Only a compact enlargement
of that ball enters the proof. -/
theorem localized_mollified_mass {k : ℕ → Space → ℝ}
    (kern : ∀ n, ContDiff ℝ ∞ (k n) ∧ HasCompactSupport (k n) ∧ (∀ p, 0 ≤ k n p) ∧
      (∫ p, k n p) = 1 ∧ Function.support (k n) ⊆ Metric.ball 0 1)
    (approx : ∀ f : Space → ℝ, LocallyIntegrable f → ∀ᵐ p : Space,
      Tendsto (fun n => (f ⋆[lsmul ℝ ℝ, volume] k n) p) atTop (𝓝 (f p)))
    {e : Space → ℝ} (loc : LocallyIntegrable e) (nn : ∀ p, 0 ≤ e p)
    (c : Space) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ x in ellipticBall c r, (e ⋆[lsmul ℝ ℝ, volume] k n) x)
      atTop (𝓝 (∫ x in ellipticBall c r, e x)) := by
  classical
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let B := ellipticBall c r
  have mB : MeasurableSet B := by
    apply IsOpen.measurableSet; unfold B ellipticBall fiveLength radius; apply isOpen_lt <;> fun_prop
  obtain ⟨_,_,cut⟩ := elliptic_ball_cutoffs
  obtain ⟨η,_,hc,one,_⟩ := cut c r (r+1) hr (by linarith)
  have sub : B ⊆ tsupport η := fun p hp => subset_tsupport η (by simp [Function.mem_support,one p hp])
  let K := tsupport η + Metric.closedBall (0 : Space) 1
  have compact : IsCompact K := (show IsCompact (tsupport η) from hc).add (isCompact_closedBall _ _)
  have near {x y : Space} (hx : x ∈ B) (hy : ‖x-y‖ ≤ 1) : y ∈ K := by
    have dist : y-x ∈ Metric.closedBall (0 : Space) 1 := by simpa [dist_zero_right,norm_sub_rev] using hy
    simpa only [add_sub_cancel] using (show x+(y-x) ∈ K from Set.add_mem_add (sub hx) dist)
  let g := K.indicator e
  have gi : Integrable g := (integrable_indicator_iff compact.measurableSet).mpr (loc.integrableOn_isCompact compact)
  have gn (p : Space) : 0 ≤ g p := by by_cases hp : p ∈ K <;> simp [g,hp,nn]
  let G := fun n => g ⋆[lsmul ℝ ℝ, volume] k n
  have ki n := (kern n).1.continuous.integrable_of_hasCompactSupport (kern n).2.1 (μ := volume)
  have fi (n : ℕ) : Integrable (G n) := gi.integrable_convolution (lsmul ℝ ℝ) (ki n)
  have fn (n : ℕ) (x : Space) : 0 ≤ G n x :=
    integral_nonneg (fun y => mul_nonneg (gn y) ((kern n).2.2.1 (x-y)))
  have mass (n : ℕ) : (∫ x, G n x) = ∫ x, g x := by
    dsimp only [G]
    rw [integral_convolution (lsmul ℝ ℝ) gi (ki n),(kern n).2.2.2.1]
    simp
  have same (n : ℕ) (x : Space) (hx : x ∈ B) : G n x = (e ⋆[lsmul ℝ ℝ, volume] k n) x := by
    apply integral_congr_ae
    filter_upwards with y
    change g y*k n (x-y) = e y*k n (x-y)
    by_cases zero : k n (x-y) = 0
    · simp [zero]
    · have hy := (kern n).2.2.2.2 zero
      rw [Metric.mem_ball,dist_zero_right] at hy
      rw [show g y = e y from Set.indicator_of_mem (near hx hy.le) e]
  have eq₁ (n : ℕ) := setIntegral_congr_fun (μ := volume) mB (same n)
  have eq₂ : (∫ x in B, g x) = ∫ x in B, e x :=
    setIntegral_congr_fun mB (fun x hx => Set.indicator_of_mem (near hx (by simp)) e)
  have result := set_mass_tendsto_of_total_mass fi gi fn gn (approx g gi.locallyIntegrable) mass mB
  rw [eq₂] at result
  exact result.congr eq₁

end
end Ericksen.Plane.RadialLift
