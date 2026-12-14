import Ericksen.NonlinearFluxTest

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Analytic inputs used by the level-set and logarithmic energy proofs in §H.6.2.
Both the classical and weak quotient equations supply this interface. -/
class MeridianEnergyFamily
    (Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop) : Prop where
  coeff_nonneg : ∀ {A ψ H C}, Law A ψ H C → 0 ≤ H
  grad_nonneg : ∀ {A ψ H C}, Law A ψ H C → 0 ≤ C
  phase_regular : ∀ {A ψ H C}, Law A ψ H C → ContDiffOn ℝ 2 ψ {y | 0 < y 0}
  grad_bound : ∀ {A ψ H C}, Law A ψ H C → halfPlaneGradientBound ψ C
  negate : ∀ {A ψ H C}, Law A ψ H C → Law A (-ψ) H C
  flux_meas : ∀ {A ψ H C}, Law A ψ H C → AEStronglyMeasurable (constitutiveField A ψ) volume
  flux_energy : ∀ {A ψ H C}, Law A ψ H C → ∀ {K : Set Space}, IsCompact K →
    IntegrableOn (fun p => pairing (constitutiveField A ψ p) (constitutiveField A ψ p)) K
  energy_integrable : ∀ {A ψ H C}, Law A ψ H C →
    LocallyIntegrable (fun p => pairing (constitutiveField A ψ p) (cartesianGradient (scalarLift ψ) p))
  elliptic : ∀ {A ψ H C lo}, Law A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    EllipticField (liftedCoefficient A) lo (2*H)
  profile {A ψ H C} (h : Law A ψ H C)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M N : ℝ}
      (bound : ∀ t, |F t| ≤ M) (slope : ∀ t, |deriv F t| ≤ N) :
      let u := scalarLift ψ
      let J := constitutiveField A ψ
      let e := fun p => pairing (J p) (cartesianGradient u p)
      let f := fun p => φ p * deriv F (u p) * e p
      let g := fun p => F (u p) * pairing (J p) (cartesianGradient φ p)
      Integrable f ∧ Integrable g ∧ (∫ p, f p) + (∫ p, g p) = 0

/-- Smooth coefficient fields satisfying classical equilibrium provide the variational inputs. -/
instance regularMeridianEnergyFamily : MeridianEnergyFamily RegularWeightedEquation where
  coeff_nonneg h := h.coeff_nonneg
  grad_nonneg h := h.grad_nonneg
  phase_regular h := h.phase_regular
  grad_bound h := h.grad_bound
  negate {A ψ H C} h := by
    refine ⟨h.coeff_nonneg,h.grad_nonneg,h.coeff_regular,h.phase_regular.neg,h.coeff_bound,?_,?_⟩
    · intro y hy
      simpa only [fderiv_neg',ContinuousLinearMap.neg_apply,neg_sq] using h.grad_bound y hy
    · intro y hy
      have fx (i : Fin 2) : (fun q : P => (q 0)^3 * quotientFlux A (-ψ) i q) =
          fun q : P => -((q 0)^3 * quotientFlux A ψ i q) := by
        funext q
        simp [quotientFlux,fderiv_neg',Fin.sum_univ_two]; ring
      simp only [fx,fderiv_neg,ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib,h.equilibrium y hy,neg_zero]
  flux_meas h := flux_aestronglyMeasurable h.phase_regular (fun i j => (h.coeff_regular i j).continuousOn)
  flux_energy := fun {_ _ _ _} h {_} hk => local_flux_energy h.coeff_nonneg (fun i j => (h.coeff_regular i j).continuousOn)
    h.coeff_bound h.phase_regular h.grad_bound hk
  energy_integrable h := h.energy_integrable
  elliptic h sym lower := lifted_ellipticity h.coeff_nonneg (fun i j => (h.coeff_regular i j).continuousOn)
    (fun y hy i j => ⟨sym y hy i j,h.coeff_bound y hy i j⟩) lower
  profile h := bounded_composition_flux_test h

end
end Ericksen.Plane.RadialLift
