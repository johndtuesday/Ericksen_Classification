import Ericksen.LogSobolevExtension

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- The Euclidean L² Poincaré inequality on translated balls for functions
with the indicated locally square-integrable distributional gradient. -/
def weakBallPoincare : Prop :=
  ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ (V : Space → ℝ) (D : Space → Space),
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
      (∫ p in B, (V p-m)^2) ≤ P₀*r^2*(∫ p in B, pairing (D p) (D p))

/-- Uniform squared mean oscillation of the locally regularized logarithm, assuming the Euclidean Poincaré inequality. The center is its actual volume average on the inner ball. Applies to any family satisfying the variational inputs. -/
theorem log_mean_oscillation_of_poincare_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] (poincare : weakBallPoincare)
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
      (∫ p in B, (v p-m)^2)/volume.real B ≤ M := by
  obtain ⟨P₀,hP,ineq⟩ := poincare
  obtain ⟨E,hE,energy⟩ := scaled_log_gradient_mean_of_energy_family (Law := Law) lo H hlo hH
  refine ⟨P₀*E,mul_nonneg hP hE,?_⟩
  intro A ψ C h sym lower a δ hδ c r hr u v B m nonneg
  obtain ⟨V,agree,Vm,Dm,localEnergy,tests⟩ := shifted_log_sobolev_extension (MeridianEnergyFamily.grad_nonneg h)
    (MeridianEnergyFamily.phase_regular h) (MeridianEnergyFamily.grad_bound h) a hδ (ellipticBall c (2*r)) nonneg
  have bp : 0 < volume.real B := by
    rw [show B = ellipticBall c r from rfl,ellipticBall_volume c hr]
    exact mul_pos fiveBall_unit_volume_pos (pow_pos hr _)
  have meas : MeasurableSet B := by
    apply IsOpen.measurableSet
    unfold B ellipticBall fiveLength radius
    apply isOpen_lt <;> fun_prop
  have same : ∀ᵐ p : Space ∂volume.restrict B, V p = v p ∧ cartesianGradient V p = cartesianGradient v p := by
    apply (ae_restrict_iff' meas).mpr
    exact agree.mono fun p hp mem => hp (lt_trans mem (by linarith : r < 2*r))
  have fv := same.mono (fun _ hp => hp.1)
  have fg := same.mono (fun _ hp => congrArg (fun d => pairing d d) hp.2)
  have mass : (∫ p in B, V p)/volume.real B = m := by rw [integral_congr_ae fv]
  obtain ⟨int,poin⟩ := ineq V (cartesianGradient V) Vm Dm localEnergy tests c r hr
  let mV := (∫ p in B, V p)/volume.real B
  have sq : (fun p => (V p-mV)^2) =ᵐ[volume.restrict B] fun p => (v p-m)^2 :=
    fv.mono fun p hp => congrArg (fun t : ℝ => t^2) (congrArg₂ (·-·) hp mass)
  have cmp : (∫ p in B, (v p-m)^2) ≤ P₀*r^2*(∫ p in B, pairing (cartesianGradient v p) (cartesianGradient v p)) := by
    calc
      _ = ∫ p in B, (V p-mV)^2 := (integral_congr_ae sq).symm
      _ ≤ _ := poin
      _ = _ := congrArg (fun t : ℝ => P₀*r^2*t) (integral_congr_ae fg)
  have sqLoc : LocallyIntegrable (fun p => V p^2) := locallyIntegrable_iff.mpr (fun K hK => (localEnergy K hK).1)
  have intSq := integrableOn_ellipticBall sqLoc c hr
  have intOne := integrableOn_ellipticBall (locallyIntegrable_const (1:ℝ)) c hr
  have intV : IntegrableOn V B := (intSq.add intOne).mono' Vm.restrict (Eventually.of_forall
    (fun p => by change |V p| ≤ (V p)^2+1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (V p-1),sq_nonneg (V p+1)]))
  refine ⟨intV.congr fv,int.congr sq,?_⟩
  have grad := (energy h sym lower a δ hδ c r hr nonneg).2
  change r^2*(∫ p in B, pairing (cartesianGradient v p) (cartesianGradient v p))/volume.real B ≤ E at grad
  apply (div_le_iff₀ bp).mpr
  have mul := mul_le_mul_of_nonneg_left ((div_le_iff₀ bp).mp grad) hP
  exact cmp.trans (by simpa only [mul_assoc] using mul)

/-- Uniform squared mean oscillation of the locally regularized logarithm,
assuming the Euclidean Poincaré inequality. The center is its actual volume
average on the inner ball. -/
theorem log_mean_oscillation_of_poincare (poincare : weakBallPoincare)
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
  @log_mean_oscillation_of_poincare_of_energy_family RegularWeightedEquation inferInstance poincare lo H hlo hH

end
end Ericksen.Plane.RadialLift
