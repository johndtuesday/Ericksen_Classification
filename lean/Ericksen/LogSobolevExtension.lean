import Ericksen.LogBallEnergy

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- A globally C² extension of the logarithm of a positive shift. Its slope is
bounded on the whole line, including below the threshold. -/
theorem shifted_log_extension (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ → ℝ, ContDiff ℝ 2 L ∧ (∀ t, |deriv L t| ≤ 2/δ) ∧
    ∀ t, a ≤ t → L t = Real.log (t-a+δ) ∧ deriv L t = (t-a+δ)⁻¹ := by
  obtain ⟨F,cF,bound,_,agree⟩ := shifted_reciprocal_test a hδ
  let L := fun t => Real.log δ + ∫ x in a..t, F x
  have der (t : ℝ) : HasDerivAt L (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cF.continuous.intervalIntegrable ..)
      cF.continuous.stronglyMeasurable.stronglyMeasurableAtFilter cF.continuous.continuousAt).const_add _
  have derEq : deriv L = F := funext fun t => (der t).deriv
  have smooth : ContDiff ℝ 2 L := by
    apply (contDiff_succ_iff_deriv (n := (1:WithTop ℕ∞))).mpr
    exact ⟨fun t => (der t).differentiableAt,by simp,derEq.symm ▸ cF⟩
  refine ⟨L,smooth,fun t => derEq.symm ▸ bound t,?_⟩
  intro t ht
  have integral : (∫ x in a..t, F x) = Real.log (t-a+δ) - Real.log (a-a+δ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (x-a+δ))
    · intro x hx
      have ge : a ≤ x := ((uIcc_of_le ht) ▸ hx : x ∈ Icc a t).1
      have pos : 0 < x-a+δ := by linarith
      rw [(agree x ge).1,one_div]
      simpa using (Real.hasDerivAt_log pos.ne').comp x (((hasDerivAt_id x).sub_const a).add_const δ)
    · exact cF.continuous.intervalIntegrable ..
  constructor
  · simp only [L,integral,sub_self,zero_add]; ring
  · simpa [derEq,one_div] using (agree t ht).1

/-- The half-plane gradient growth hypothesis is stable under a C¹ scalar
composition whose derivative is globally bounded. -/
theorem halfPlaneGradientBound_comp {ψ : P → ℝ} {C N : ℝ}
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {L : ℝ → ℝ} (dL : Differentiable ℝ L) (bound : ∀ t, |deriv L t| ≤ N) :
    halfPlaneGradientBound (L ∘ ψ) (N*C) := by
  intro y hy
  have dψ := (reg.differentiableOn (by norm_num)).differentiableAt
    ((isOpen_lt continuous_const (continuous_apply (0:Fin 2))).mem_nhds hy)
  have chain := ((dL _).hasDerivAt.comp_hasFDerivAt y dψ.hasFDerivAt).fderiv
  rw [chain]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  have b : (deriv L (ψ y))^2 ≤ N^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound (ψ y)) 2
  have est := mul_le_mul b (grad y hy) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg N)
  exact est.trans_eq (by ring)

private theorem gradient_eq_of_fderiv_eq {u v : Space → ℝ} {p : Space}
    (du : DifferentiableAt ℝ u p) (dv : DifferentiableAt ℝ v p)
    (same : fderiv ℝ u p = fderiv ℝ v p) : cartesianGradient u p = cartesianGradient v p := by
  have eq (w : Space) : pairing w (cartesianGradient u p) = pairing w (cartesianGradient v p) := by
    rw [pairing_gradient_eq_fderiv du,pairing_gradient_eq_fderiv dv,same]
  apply Prod.ext
  · funext i
    simpa [pairing,basisVector] using eq (basisVector i,0)
  · simpa [pairing] using eq (0,1)

/-- A regularized log on a ball admitting the stated shift is the restriction,
in value and Cartesian gradient almost everywhere, of a global locally H¹
function. The extension has the ordinary distributional gradient across the
axis, in every direction and for every smooth compactly supported test. -/
theorem shifted_log_sobolev_extension {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (s : Set Space)
    (nonneg : ∀ᵐ p : Space, p ∈ s → a ≤ scalarLift ψ p) :
    let v := fun p => Real.log (scalarLift ψ p-a+δ)
    ∃ V : Space → ℝ,
      (∀ᵐ p : Space, p ∈ s → V p = v p ∧ cartesianGradient V p = cartesianGradient v p) ∧
      AEStronglyMeasurable V volume ∧ AEStronglyMeasurable (cartesianGradient V) volume ∧
      (∀ K : Set Space, IsCompact K → IntegrableOn (fun p => V p^2) K ∧
        IntegrableOn (fun p => pairing (cartesianGradient V p) (cartesianGradient V p)) K) ∧
      ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Space,
        Integrable (fun p => V p * pairing w (cartesianGradient φ p)) ∧
        Integrable (fun p => φ p * pairing w (cartesianGradient V p)) ∧
        (∫ p, V p * pairing w (cartesianGradient φ p)) =
          -(∫ p, φ p * pairing w (cartesianGradient V p)) := by
  intro v
  obtain ⟨L,cL,bL,agree⟩ := shifted_log_extension a hδ
  let N := 2/δ
  have pos : 0 ≤ N := by dsimp [N]; positivity
  have comp := halfPlaneGradientBound_comp reg grad (cL.differentiable (by norm_num)) bL
  have smooth : ContDiffOn ℝ 2 (L ∘ ψ) {y | 0 < y 0} := cL.comp_contDiffOn reg
  -- The distributional gradient part of the axis extension needs no flux
  -- equation. A zero flux instantiates that independent part of the theorem.
  have weak := weak_axis_extension (fun _ _ _ => 0) (L ∘ ψ) 0 (N*C) le_rfl (mul_nonneg pos hC)
    (fun _ _ => contDiffOn_const) smooth (fun _ _ _ _ => by simp) comp (by simp [quotientFlux])
  refine ⟨scalarLift (L ∘ ψ),?_,scalar_aestronglyMeasurable smooth.continuousOn,
    gradient_aestronglyMeasurable smooth,weak.1,fun φ dφ hc w => (weak.2 φ dφ hc).1 w⟩
  filter_upwards [nonneg,ae_positive_radius] with p hp radial
  intro mem
  obtain ⟨value,slope⟩ := agree _ (hp mem)
  refine ⟨value,?_⟩
  have du := (scalarLift_contDiffAt_regular reg radial).differentiableAt le_rfl
  have dV := (((cL.differentiable (by norm_num)) _).hasDerivAt.comp_hasFDerivAt p du.hasFDerivAt)
  have hp' : 0 < scalarLift ψ p-a+δ := by linarith [hp mem]
  have dv := (Real.hasDerivAt_log hp'.ne').comp_hasFDerivAt p ((du.hasFDerivAt.sub_const a).add_const δ)
  apply gradient_eq_of_fderiv_eq dV.differentiableAt dv.differentiableAt
  rw [dV.fderiv,dv.fderiv,slope]

end
end Ericksen.Plane.RadialLift
