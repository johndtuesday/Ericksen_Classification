import Ericksen.InteriorEstimate

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Smooth positive-radius equation and entry and gradient bounds used in H.6.2. -/
structure RegularWeightedEquation (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (H C : ℝ) : Prop where
  coeff_nonneg : 0 ≤ H
  grad_nonneg : 0 ≤ C
  coeff_regular : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0}
  phase_regular : ContDiffOn ℝ 2 ψ {y | 0 < y 0}
  coeff_bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H
  grad_bound : halfPlaneGradientBound ψ C
  equilibrium : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
    (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0

private theorem pairing_locally_integrable {v w : Space → Space}
    (mv : AEStronglyMeasurable v volume) (mw : AEStronglyMeasurable w volume)
    (ev : ∀ K : Set Space, IsCompact K → IntegrableOn (fun p => pairing (v p) (v p)) K)
    (ew : ∀ K : Set Space, IsCompact K → IntegrableOn (fun p => pairing (w p) (w p)) K) :
    LocallyIntegrable (fun p => pairing (v p) (w p)) := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have cp : Continuous (fun p : Space × Space => pairing p.1 p.2) := by unfold pairing; fun_prop
  apply ((ev K hk).add (ew K hk)).mono' (cp.comp_aestronglyMeasurable (mv.prodMk mw)).restrict
  filter_upwards with p
  let a := pairing (v p) (v p)
  let b := pairing (w p) (w p)
  let e := pairing (v p) (w p)
  change |e| ≤ a + b
  have ha : 0 ≤ a := pairing_nonneg _
  have hb : 0 ≤ b := pairing_nonneg _
  have hs : e^2 ≤ a*b := pairing_sq_le _ _
  apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg ha hb)).mp
  rw [sq_abs]
  nlinarith [sq_nonneg (a-b),mul_nonneg ha hb]

/-- Local integrability of the constitutive energy density on the entire lift. -/
theorem RegularWeightedEquation.energy_integrable {A ψ H C} (h : RegularWeightedEquation A ψ H C) :
    LocallyIntegrable (fun p => pairing (constitutiveField A ψ p) (cartesianGradient (scalarLift ψ) p)) := by
  apply pairing_locally_integrable (flux_aestronglyMeasurable h.phase_regular (fun i j => (h.coeff_regular i j).continuousOn))
    (gradient_aestronglyMeasurable h.phase_regular)
  · exact fun _ hk => local_flux_energy h.coeff_nonneg (fun i j => (h.coeff_regular i j).continuousOn)
      h.coeff_bound h.phase_regular h.grad_bound hk
  · exact fun _ hk => (local_phase_and_gradient_energy h.grad_nonneg h.phase_regular h.grad_bound hk).2

/-- A bounded differentiable function of the phase times a compact test is
admissible across the axis. The derivative of the scalar profile is bounded. -/
theorem bounded_composition_flux_test {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M N : ℝ}
    (bound : ∀ t, |F t| ≤ M) (slope : ∀ t, |deriv F t| ≤ N) :
    let u := scalarLift ψ
    let J := constitutiveField A ψ
    let e := fun p => pairing (J p) (cartesianGradient u p)
    let f := fun p => φ p * deriv F (u p) * e p
    let g := fun p => F (u p) * pairing (J p) (cartesianGradient φ p)
    Integrable f ∧ Integrable g ∧ (∫ p, f p) + (∫ p, g p) = 0 := by
  intro u J e f g
  have mu := scalar_aestronglyMeasurable h.phase_regular.continuousOn
  have it : Integrable (fun p => φ p * e p) :=
    h.energy_integrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have i1 := it.bdd_mul ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable mu) ⟨N,fun x => slope (u x)⟩
  have i2 := (weak_test_integrability h.coeff_nonneg h.grad_nonneg (fun i j => (h.coeff_regular i j).continuousOn)
    h.coeff_bound h.phase_regular h.grad_bound hφ hc).2
  have fi : Integrable f := by simpa only [f,mul_left_comm,mul_assoc] using i1
  have gi : Integrable g := i2.bdd_mul (hF.continuous.comp_aestronglyMeasurable mu) ⟨M,fun x => bound (u x)⟩
  refine ⟨fi,gi,?_⟩
  obtain ⟨L,T,hL,hT,height,testBound⟩ := compact_test_bounds hφ.continuous hc
  let a := fun p => φ p * F (u p)
  have aBound (p : Space) : |a p| ≤ T*M := (abs_mul ..).le.trans (mul_le_mul (testBound p) (bound _) (abs_nonneg _) hT)
  have hM : 0 ≤ M := (abs_nonneg _).trans (bound 0)
  have limitErr := cutoff_flux_tendsto A ψ h.coeff_nonneg h.grad_nonneg hL.le (mul_nonneg hT hM)
    h.coeff_bound (h.phase_regular.differentiableOn (by norm_num)) h.grad_bound a aBound
  have bulk := integral_cutoff_tendsto (fi.add gi)
  rw [←integral_add fi gi]
  apply tendsto_nhds_unique bulk
  have lim := limitErr.neg
  rw [neg_zero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ep : 0 < ε := he
  let t := fun p => axisCutoff ε p * a p
  have ts : ContDiff ℝ 1 t := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : 0 < radius p.1
    · exact ((axisCutoff_smooth ep).of_le (by simp)).contDiffAt.mul
        ((hφ.of_le (by simp)).contDiffAt.mul (hF.contDiffAt.comp p (scalarLift_contDiffAt_regular h.phase_regular hp)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have cr : Continuous (fun q : Space => radius q.1) := by unfold radius; fun_prop
      filter_upwards [cr.continuousAt.eventually_lt continuousAt_const ((le_of_not_gt hp).trans_lt ep)] with q hq
      simp [t,axisCutoff_zero ep hq.le]
  have tc : HasCompactSupport t :=
    HasCompactSupport.mul_left (HasCompactSupport.mul_right hc (f' := fun p => F (u p)))
  have tz (p : Space) (hp : radius p.1 ≤ ε) : t p = 0 := by simp [t,axisCutoff_zero ep hp]
  have ⟨ti,zero⟩ := punctured_flux_test_c1 h.coeff_regular h.phase_regular h.equilibrium ts tc ep tz
  let err := fun p => a p * pairing (J p) (cartesianGradient (axisCutoff ε) p)
  let b := fun p => axisCutoff ε p * (f p + g p)
  have bi : Integrable b := cutoff_mul_integrable (fi.add gi) ep
  have prod : (fun p => pairing (J p) (cartesianGradient t p)) =ᵐ[volume] fun p => b p + err p := by
    filter_upwards [ae_positive_radius] with p hp
    have du := (scalarLift_contDiffAt_regular h.phase_regular hp).differentiableAt le_rfl
    have df := (hF.differentiable le_rfl (u p)).hasDerivAt.comp_hasFDerivAt p du.hasFDerivAt
    have dφ := (hφ.differentiable (by simp)).differentiableAt (x := p)
    have χ := ((axisCutoff_smooth ep).differentiable (by simp)).differentiableAt (x := p)
    have da := dφ.hasFDerivAt.mul df
    have dt := χ.hasFDerivAt.mul da
    dsimp only [b,err,f,g,e,a]
    rw [pairing_gradient_eq_fderiv ((ts.differentiable le_rfl).differentiableAt), pairing_gradient_eq_fderiv du,
      pairing_gradient_eq_fderiv dφ,pairing_gradient_eq_fderiv χ]
    change fderiv ℝ t p (J p) = _
    rw [show fderiv ℝ t p = _ from dt.fderiv]
    simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,u]
    ring
  have ei : Integrable err := (ti.sub bi).congr (prod.mono fun p hp => by
    change pairing (J p) (cartesianGradient t p) - b p = err p
    exact sub_eq_of_eq_add (hp.trans (add_comm ..)) )
  have whole : (∫ p in cutoffShell ε L, err p) = ∫ p, err p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    by_cases mem : p ∈ tsupport φ
    · have out : radius p.1 < ε ∨ 2*ε < radius p.1 := by
        by_cases low : ε ≤ radius p.1
        · exact Or.inr (lt_of_not_ge (fun high => hp ⟨low,high,height p mem⟩))
        · exact Or.inl (lt_of_not_ge low)
      simp [err,cutoff_derivative_zero_outside ep out]
    · simp [err,a,image_eq_zero_of_nmem_tsupport mem]
  have eq := integral_congr_ae prod
  rw [integral_add bi ei,zero] at eq
  change -(∫ p in cutoffShell ε L, err p) = ∫ p, b p
  rw [whole]
  linarith

end
end Ericksen.Plane.RadialLift
