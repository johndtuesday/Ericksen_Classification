import Ericksen.WeakQuotientLifting
import Ericksen.MeridianEnergyFamily

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- Bounded Borel mobility, a C² positive-radius phase with C/r gradient,
and the original two-dimensional homogeneous weak equation. -/
structure WeakQuotientEquation (A : P→Fin 2→Fin 2→ℝ) (ψ : P→ℝ) (H C : ℝ) : Prop where
  coeff_nonneg : 0≤H
  grad_nonneg : 0≤C
  measurable : ∀ i j,Measurable (fun y=>A y i j)
  coeff_bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H
  phase_regular : ContDiffOn ℝ 2 ψ {y | 0<y 0}
  grad_bound : halfPlaneGradientBound ψ C
  balance : quotientMeridianBalance A ψ

/-- Reversing the phase reverses the two flux components and preserves weak equilibrium. -/
theorem weak_quotient_neg {A ψ H C} (h : WeakQuotientEquation A ψ H C) :
    WeakQuotientEquation A (-ψ) H C := by
  refine ⟨h.coeff_nonneg,h.grad_nonneg,h.measurable,h.coeff_bound,h.phase_regular.neg,?_,?_⟩
  · intro y hy
    simpa only [fderiv_neg',ContinuousLinearMap.neg_apply,neg_sq] using h.grad_bound y hy
  · intro t ct hc cut
    have eq (y : P) : meridianWork A (-ψ) t y = -meridianWork A ψ t y := by
      simp [meridianWork,quotientFlux,fderiv_neg',Fin.sum_univ_two]
      ring
    simp only [eq,integral_neg,h.balance t ct hc cut,neg_zero]

/-- Every weak quotient supplies the level and logarithmic tests used in
the five-dimensional oscillation proof. -/
instance weakMeridianEnergyFamily : MeridianEnergyFamily WeakQuotientEquation where
  coeff_nonneg h := h.coeff_nonneg
  grad_nonneg h := h.grad_nonneg
  phase_regular h := h.phase_regular
  grad_bound h := h.grad_bound
  negate h := weak_quotient_neg h
  flux_meas h := measurable_radial_flux (measurable_radial_entries h.measurable) h.phase_regular
  flux_energy := fun {_ _ _ _} h {_} hk => measurable_flux_local_energy (measurable_radial_entries h.measurable)
    h.coeff_nonneg h.coeff_bound h.phase_regular h.grad_bound hk
  energy_integrable h := locally_integrable_energy_pair
    (measurable_radial_flux (measurable_radial_entries h.measurable) h.phase_regular)
    (gradient_aestronglyMeasurable h.phase_regular)
    (fun _ hk=>measurable_flux_local_energy (measurable_radial_entries h.measurable)
      h.coeff_nonneg h.coeff_bound h.phase_regular h.grad_bound hk)
    (fun _ hk=>(local_phase_and_gradient_energy h.grad_nonneg h.phase_regular h.grad_bound hk).2)
  elliptic h sym lower := rough_radial_ellipticity (measurable_radial_entries h.measurable)
    h.coeff_nonneg (fun y hy i j=>⟨sym y hy i j,h.coeff_bound y hy i j⟩) lower
  profile h := measurable_profile_balance (measurable_radial_entries h.measurable)
    h.coeff_nonneg h.grad_nonneg h.coeff_bound h.phase_regular h.grad_bound
    (lift_weak_meridian_balance h.measurable h.coeff_nonneg h.coeff_bound h.phase_regular h.grad_bound h.balance)

end
end Ericksen.Variable

