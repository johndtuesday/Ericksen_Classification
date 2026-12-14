import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff
noncomputable section

/-- Real-integral version of Fatou with a convergent upper bound. In
particular it proves that the limiting integral is finite. -/
theorem integrable_limit_of_integral_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (conv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (bd : ∀ n, (∫ x, f n x ∂μ) ≤ b n) (hb : Tendsto b atTop (𝓝 B)) (pos : 0 ≤ B) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ B := by
  have m := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hf n).aestronglyMeasurable) conv
  have p : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ :=
        lintegral_congr_ae (conv.mono fun x hx => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf n).aemeasurable)
      _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards with n
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hn n)]
        exact ENNReal.ofReal_le_ofReal (bd n)
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb).liminf_eq
  have ig : Integrable g μ := ⟨m,(hasFiniteIntegral_iff_ofReal hg).mpr (p.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal ig hg] at p
  exact ⟨ig,(ENNReal.ofReal_le_ofReal_iff pos).mp p⟩

/-- The squared L^(10/3) norm of a compact C¹ scalar function in dimension
five is at most a single constant times the Cartesian operator-norm energy. -/
theorem smooth_five_sobolev :
    let E := (Fin 4 → ℝ) × ℝ
    ∃ S : ℝ, 0 < S ∧ ∀ {v : E → ℝ}, ContDiff ℝ 1 v → HasCompactSupport v →
      Integrable (fun p => |v p| ^ (10/3 : ℝ)) ∧
      (∫ p, |v p| ^ (10/3 : ℝ)) ^ (3/5 : ℝ) ≤ S * ∫ p, ‖fderiv ℝ v p‖^2 := by
  intro E
  letI : (volume : Measure E).IsAddHaarMeasure := by
    change (volume : Measure ((Fin 4 → ℝ) × ℝ)).IsAddHaarMeasure
    rw [Measure.volume_eq_prod]; infer_instance
  let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) 2
  refine ⟨(S:ℝ)^2+1,by positivity,?_⟩
  intro v hv hc
  let q : ℝ≥0 := 10/3
  have dim : Module.finrank ℝ E = 5 := by simp [E,Module.finrank_prod]
  have est := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E) hv hc
    (p := 2) (p' := q) (by norm_num) (by rw [dim]; norm_num) (by rw [dim]; norm_num [q])
  have mv : MemLp v (q : ℝ≥0∞) volume := hv.continuous.memLp_of_hasCompactSupport hc
  have md : MemLp (fderiv ℝ v) (2:ℝ≥0∞) volume :=
    (hv.continuous_fderiv le_rfl).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hq : (q : ℝ≥0∞).toReal = (10/3:ℝ) := by norm_num [q]
  have nz : (q:ℝ≥0∞) ≠ 0 := by norm_num [q]
  have iv := mv.integrable_norm_rpow nz ENNReal.coe_ne_top
  simp only [hq,Real.norm_eq_abs] at iv
  refine ⟨iv,?_⟩
  change eLpNorm v (q:ℝ≥0∞) volume ≤ (S:ℝ≥0∞) * eLpNorm (fderiv ℝ v) 2 volume at est
  rw [mv.eLpNorm_eq_integral_rpow_norm nz ENNReal.coe_ne_top,
    md.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at est
  simp only [hq,ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two] at est
  let I := ∫ p, |v p|^(10/3:ℝ)
  let J := ∫ p, ‖fderiv ℝ v p‖^2
  have ni : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have nj : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hs : 0 ≤ (S:ℝ) := S.coe_nonneg
  have bound : I^(3/10:ℝ) ≤ (S:ℝ)*J^(1/2:ℝ) := by
    rw [ENNReal.coe_nnreal_eq S, ← ENNReal.ofReal_mul hs] at est
    convert (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs (Real.rpow_nonneg nj _))).mp est using 1 <;> norm_num [I,J]
  have sq := pow_le_pow_left₀ (Real.rpow_nonneg ni _) bound 2
  have idI : (I^(3/10:ℝ))^2 = I^(3/5:ℝ) := by
    rw [←Real.rpow_mul_natCast ni]; norm_num
  have idJ : (J^(1/2:ℝ))^2 = J := by rw [←Real.rpow_mul_natCast nj]; norm_num
  rw [idI,mul_pow,idJ] at sq
  exact sq.trans (by change (S:ℝ)^2*J ≤ ((S:ℝ)^2+1)*J; linarith)
end
end Ericksen.Plane.RadialLift
