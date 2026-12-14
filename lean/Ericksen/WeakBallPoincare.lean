import Ericksen.SmoothBallPoincare
import Ericksen.MollifiedEnergy
import Ericksen.MollifiedBallAverage

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory ContinuousLinearMap Phase
open scoped ContDiff Convolution
noncomputable section

/-- A dimension-five ball Poincaré bound for the distributional gradient.
The constant 64 works on every translated Euclidean ball at every positive
radius. No classical derivative of the input field is assumed. -/
theorem weak_ball_poincare_64 (V : Space → ℝ) (D : Space → Space) :
    AEStronglyMeasurable V volume → AEStronglyMeasurable D volume →
    (∀ K : Set Space, IsCompact K → IntegrableOn (fun p => V p^2) K ∧
      IntegrableOn (fun p => pairing (D p) (D p)) K) →
    (∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Space,
      Integrable (fun p => V p*pairing w (cartesianGradient φ p)) ∧
      Integrable (fun p => φ p*pairing w (D p)) ∧
      (∫ p, V p*pairing w (cartesianGradient φ p)) = -(∫ p, φ p*pairing w (D p))) →
    ∀ (c : Space) (r : ℝ), 0 < r →
      let B := ellipticBall c r
      let m := (∫ p in B, V p)/volume.real B
      IntegrableOn (fun p => (V p-m)^2) B ∧
      (∫ p in B, (V p-m)^2) ≤ 64*r^2*(∫ p in B, pairing (D p) (D p)) := by
  intro Vm _Dm localSq weak c r hr B m
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let e := fun p => pairing (D p) (D p)
  have ei : LocallyIntegrable e := locallyIntegrable_iff.mpr (fun K hK => (localSq K hK).2)
  have loc : LocallyIntegrable V := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have one : IntegrableOn (fun _ : Space => (1:ℝ)) K := continuous_const.continuousOn.integrableOn_compact hK
    apply ((localSq K hK).1.add one).mono' Vm.restrict
    filter_upwards with p
    change |V p| ≤ V p^2+1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (V p-1),sq_nonneg (V p+1)]
  obtain ⟨k,kern,approx⟩ := cartesian_mollifiers
  let F := fun n => V ⋆[L, volume] k n
  let E := fun n => e ⋆[L, volume] k n
  let avg := fun n => (∫ x in B, F n x)/volume.real B
  have smooth (n : ℕ) : ContDiff ℝ 1 (F n) := (kern n).2.1.contDiff_convolution_right L loc
    ((kern n).1.of_le (by simp))
  have meanlim : Tendsto avg atTop (𝓝 m) := (localized_mollified_integral kern approx loc c hr).div_const _
  have flim : ∀ᵐ x ∂volume.restrict B, Tendsto (fun n => F n x) atTop (𝓝 (V x)) :=
    ae_restrict_of_ae (approx V loc)
  have elim : Tendsto (fun n => ∫ x in B, E n x) atTop (𝓝 (∫ x in B, e x)) :=
    localized_mollified_mass kern approx ei (fun _ => pairing_nonneg _) c hr
  have comp (n : ℕ) : (∫ x in B, pairing (cartesianGradient (F n) x) (cartesianGradient (F n) x)) ≤
      ∫ x in B, E n x := by
    have regE : ContDiff ℝ ∞ (E n) := (kern n).2.1.contDiff_convolution_right L ei (kern n).1
    have cE := regE.continuous
    apply integral_mono (integrableOn_ellipticBall (continuous_cartesian_energy (smooth n)).locallyIntegrable c hr)
      (integrableOn_ellipticBall cE.locallyIntegrable c hr)
    intro x
    exact mollified_gradient_energy loc ei (fun φ hφ hc w => (weak φ hφ hc w).2)
      (kern n).1 (kern n).2.1 (kern n).2.2.1 (kern n).2.2.2.1 x
  let f := fun n p => (F n p-avg n)^2
  have sq (n : ℕ) := smooth_ball_poincare (smooth n) c hr
  have bound (n : ℕ) : (∫ p in B, f n p) ≤ (64*r^2)*(∫ p in B, E n p) :=
    (sq n).2.trans (mul_le_mul_of_nonneg_left (comp n) (by positivity))
  exact integrable_limit_of_integral_bounds (fun n => (sq n).1)
    (fun n => Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ => sq_nonneg _))
    (flim.mono (fun x hx => (hx.sub meanlim).pow 2)) bound
    ((tendsto_const_nhds (x := 64*r^2)).mul elim)
    (mul_nonneg (by positivity) (integral_nonneg (fun _ => pairing_nonneg _)))

/-- The exact weak Poincaré proposition archived in the log-energy release. -/
theorem weakBallPoincare_checked : weakBallPoincare := ⟨64,by norm_num,weak_ball_poincare_64⟩

/-- Uniform mean-square oscillation of the shifted regularized logarithm, with the center equal to its actual volume average and the lower shift assumed only almost everywhere on the doubled ball. Applies to any family satisfying the variational inputs. -/
theorem lifted_log_mean_oscillation_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law]
    (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, Law A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r : ℝ), 0 < r →
      let u := scalarLift ψ
      let v := fun p => Real.log (u p-a+δ)
      let B := ellipticBall c r
      let m := (∫ p in B, v p)/volume.real B
      (∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → a ≤ u p) →
      IntegrableOn v B ∧ IntegrableOn (fun p => (v p-m)^2) B ∧
      (∫ p in B, (v p-m)^2)/volume.real B ≤ M :=
  log_mean_oscillation_of_poincare_of_energy_family (Law := Law) weakBallPoincare_checked lo H hlo hH

/-- Uniform mean-square oscillation of the shifted regularized logarithm,
with the center equal to its actual volume average and the lower shift
assumed only almost everywhere on the doubled ball. -/
theorem lifted_log_mean_oscillation
    (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, RegularWeightedEquation A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r : ℝ), 0 < r →
      let u := scalarLift ψ
      let v := fun p => Real.log (u p-a+δ)
      let B := ellipticBall c r
      let m := (∫ p in B, v p)/volume.real B
      (∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → a ≤ u p) →
      IntegrableOn v B ∧ IntegrableOn (fun p => (v p-m)^2) B ∧
      (∫ p in B, (v p-m)^2)/volume.real B ≤ M :=
  @lifted_log_mean_oscillation_of_energy_family RegularWeightedEquation inferInstance lo H hlo hH

end
end Ericksen.Plane.RadialLift
