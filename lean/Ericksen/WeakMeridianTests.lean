import Ericksen.MeasurableRotationFlux

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

open MeasureTheory Ericksen.Plane.RadialLift

/-- The weak divergence equation on the punctured five-dimensional lift,
tested outside tubes of arbitrary positive radius. -/
def puncturedMeridianBalance (A : P→Fin 2→Fin 2→ℝ) (ψ : P→ℝ) : Prop :=
  ∀ (t : Space→ℝ),ContDiff ℝ 1 t → HasCompactSupport t → ∀ ε : ℝ,0<ε →
    (∀ p : Space,radius p.1≤ε → t p=0) →
      ∫ p,pairing (constitutiveField A ψ p) (cartesianGradient t p)=0

/-- A classical quotient with C¹ entries satisfies the punctured weak equation. -/
theorem punctured_balance_of_regular {A ψ H C} (h : RegularWeightedEquation A ψ H C) :
    puncturedMeridianBalance A ψ :=
  fun _ t hc _ ep cut=>(punctured_flux_test_c1 h.coeff_regular h.phase_regular h.equilibrium t hc ep cut).2

/-- Pairings of measurable vector fields of locally finite quadratic mass are locally integrable. -/
theorem locally_integrable_energy_pair {F G : Space→Space} (mF : AEStronglyMeasurable F volume)
    (mG : AEStronglyMeasurable G volume)
    (eF : ∀ K : Set Space,IsCompact K → IntegrableOn (fun p=>pairing (F p) (F p)) K)
    (eG : ∀ K : Set Space,IsCompact K → IntegrableOn (fun p=>pairing (G p) (G p)) K) :
    LocallyIntegrable (fun p=>pairing (F p) (G p)) := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have cp : Continuous (fun z : Space×Space=>pairing z.1 z.2):=by unfold pairing;fun_prop
  apply ((eF K hk).add (eG K hk)).mono' (cp.comp_aestronglyMeasurable (mF.prodMk mG)).restrict
  filter_upwards with p
  change |pairing (F p) (G p)|≤pairing (F p) (F p)+pairing (G p) (G p)
  apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg (pairing_nonneg _) (pairing_nonneg _))).mp
  rw [sq_abs]
  nlinarith [pairing_sq_le (F p) (G p),sq_nonneg (pairing (F p) (F p)-pairing (G p) (G p)),
    mul_nonneg (pairing_nonneg (F p)) (pairing_nonneg (G p))]

/-- Compact C¹ tests have integrable pairings with a locally square-integrable
measurable flux, including when the test crosses the axis. -/
theorem locally_square_flux_test {J : Space→Space} (mJ : AEStronglyMeasurable J volume)
    (energy : ∀ K : Set Space,IsCompact K → IntegrableOn (fun p=>pairing (J p) (J p)) K)
    {t : Space→ℝ} (ct : ContDiff ℝ 1 t) (hc : HasCompactSupport t) :
    Integrable (fun p=>pairing (J p) (cartesianGradient t p)) := by
  let D (v : Space→L[ℝ]ℝ) : Space:=(fun i=>v (basisVector i,0),v (0,1))
  have cD : Continuous D:=(continuous_pi fun _=>continuous_id.clm_apply continuous_const).prodMk
    (continuous_id.clm_apply continuous_const)
  have eq : cartesianGradient t=D ∘ fderiv ℝ t := by
    funext p;apply Prod.ext
    · funext i
      simpa [pairing,basisVector,D,Function.comp_def] using
        pairing_gradient_eq_fderiv ((ct.differentiable le_rfl).differentiableAt (x:=p)) ((basisVector i,0):Space)
    · simpa [pairing,D,Function.comp_def] using
        pairing_gradient_eq_fderiv ((ct.differentiable le_rfl).differentiableAt (x:=p)) ((0,1):Space)
  have cm : Continuous (cartesianGradient t):=eq ▸ cD.comp (ct.continuous_fderiv le_rfl)
  have cs : HasCompactSupport (cartesianGradient t):=eq ▸ (hc.fderiv ℝ).comp_left (g:=D) (by ext <;> simp [D])
  have pairC : Continuous (fun z : Space×Space=>pairing z.1 z.2):=by unfold pairing;fun_prop
  have sq:=pairC.comp (cm.prodMk cm)
  have loc:=locally_integrable_energy_pair mJ cm.aestronglyMeasurable energy (fun K hK=>sq.continuousOn.integrableOn_compact hK)
  have support : Function.support (fun p=>pairing (J p) (cartesianGradient t p))⊆tsupport (cartesianGradient t) := by
    apply Function.support_subset_iff'.mpr
    intro p outside
    simp [image_eq_zero_of_nmem_tsupport outside,pairing]
  exact (integrableOn_iff_integrable_of_support_subset support).mp (loc.integrableOn_isCompact cs)

end
end Ericksen.Variable
