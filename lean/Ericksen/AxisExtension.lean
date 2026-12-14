import Ericksen.AxisGreen

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

theorem compact_test_bounds {φ : Space → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ L T : ℝ, 0 < L ∧ 0 ≤ T ∧ (∀ p ∈ tsupport φ, |p.2| ≤ L) ∧ ∀ p, |φ p| ≤ T := by
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuousOn (continuous_snd : Continuous (fun p : Space => p.2)).continuousOn
  obtain ⟨n,hn⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max m 1,max n 0,lt_of_lt_of_le zero_lt_one (le_max_right ..),le_max_right ..,
    fun p hp => (hm p hp).trans (le_max_left ..),?_⟩
  intro p
  by_cases hp : p ∈ tsupport φ
  · exact (hn p hp).trans (le_max_left ..)
  · simp [image_eq_zero_of_nmem_tsupport hp]

theorem cutoff_mul_integrable {f : Space → ℝ} (hf : Integrable f) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun p => axisCutoff ε p * f p) :=
  hf.bdd_mul (axisCutoff_smooth he).continuous.aestronglyMeasurable ⟨1,fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ axisCutoff ε p from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _⟩

theorem cutoff_derivative_zero_outside {ε : ℝ} (he : 0 < ε) {p : Space}
    (h : radius p.1 < ε ∨ 2*ε < radius p.1) (v : Space) :
    pairing v (cartesianGradient (axisCutoff ε) p) = 0 := by
  have cr : Continuous (fun q : Space => radius q.1) := by unfold radius; fun_prop
  rw [pairing_gradient_eq_fderiv (((axisCutoff_smooth he).differentiable (by simp)).differentiableAt)]
  rcases h with h | h
  · have eq : axisCutoff ε =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [cr.continuousAt.eventually_lt continuousAt_const h] with q hq
      exact axisCutoff_zero he hq.le
    simp [eq.fderiv_eq]
  · have eq : axisCutoff ε =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [continuousAt_const.eventually_lt cr.continuousAt h] with q hq
      exact axisCutoff_one he hq.le
    simp [eq.fderiv_eq]

/-- Integrated product rule. The derivative-of-cutoff term is supported in
the actual finite-height shell. Integrability of that term follows by subtraction. -/
private theorem split_cutoff {φ a : Space → ℝ} {w : Space → Space} {ε L : ℝ} (he : 0 < ε)
    (hφ : ContDiff ℝ ∞ φ) (height : ∀ p ∈ tsupport φ, |p.2| ≤ L)
    (bulk : Integrable (fun p => a p * pairing (w p) (cartesianGradient φ p)))
    (test : Integrable (fun p => a p * pairing (w p) (cartesianGradient (axisCutoff ε * φ) p))) :
    (∫ p, a p * pairing (w p) (cartesianGradient (axisCutoff ε * φ) p)) =
    (∫ p, axisCutoff ε p * (a p * pairing (w p) (cartesianGradient φ p))) +
    (∫ p in cutoffShell ε L, φ p * a p * pairing (w p) (cartesianGradient (axisCutoff ε) p)) := by
  let b := fun p => axisCutoff ε p * (a p * pairing (w p) (cartesianGradient φ p))
  let e := fun p => φ p * a p * pairing (w p) (cartesianGradient (axisCutoff ε) p)
  let t := fun p => a p * pairing (w p) (cartesianGradient (axisCutoff ε * φ) p)
  have sum (p : Space) : t p = b p + e p := by
    have dc := ((axisCutoff_smooth he).differentiable (by simp)).differentiableAt (x := p)
    have df := (hφ.differentiable (by simp)).differentiableAt (x := p)
    dsimp only [t,b,e]
    simp only [Pi.mul_def] at *
    rw [pairing_gradient_eq_fderiv (dc.mul df),pairing_gradient_eq_fderiv df,pairing_gradient_eq_fderiv dc,
      fderiv_mul dc df]
    simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    ring
  have ib : Integrable b := cutoff_mul_integrable bulk he
  have ie : Integrable e := (test.sub ib).congr (Eventually.of_forall (fun p => by
    change t p - b p = e p
    linarith [sum p]))
  have shell : (∫ p in cutoffShell ε L, e p) = ∫ p, e p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    by_cases h : p ∈ tsupport φ
    · have outside : radius p.1 < ε ∨ 2*ε < radius p.1 := by
        by_cases lo : ε ≤ radius p.1
        · exact Or.inr (lt_of_not_ge (fun hi => hp ⟨lo,hi,height p h⟩))
        · exact Or.inl (lt_of_not_ge lo)
      simp [e,cutoff_derivative_zero_outside he outside]
    · simp [e,image_eq_zero_of_nmem_tsupport h]
  change (∫ p, t p) = (∫ p, b p) + ∫ p in cutoffShell ε L, e p
  rw [shell,funext sum,integral_add ib ie]

/-- Full distributional extension. The lifted phase, its actual Cartesian
gradient, and the constitutive flux are tested across the axis with ordinary
product Lebesgue measure. All integrability assertions are part of the conclusion. -/
theorem weak_axis_extension (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (H C : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H) (grad : halfPlaneGradientBound ψ C)
    (eqn : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
      (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0) :
    (∀ K : Set Space, IsCompact K →
      IntegrableOn (fun p => scalarLift ψ p ^ 2) K ∧ IntegrableOn
        (fun p => pairing (cartesianGradient (scalarLift ψ) p) (cartesianGradient (scalarLift ψ) p)) K) ∧
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ v : Space, Integrable (fun p => scalarLift ψ p * pairing v (cartesianGradient φ p)) ∧
        Integrable (fun p => φ p * pairing v (cartesianGradient (scalarLift ψ) p)) ∧
        (∫ p, scalarLift ψ p * pairing v (cartesianGradient φ p)) =
          -(∫ p, φ p * pairing v (cartesianGradient (scalarLift ψ) p))) ∧
      Integrable (fun p => pairing (constitutiveField A ψ p) (cartesianGradient φ p)) ∧
        (∫ p, pairing (constitutiveField A ψ p) (cartesianGradient φ p)) = 0 := by
  refine ⟨fun _ hK => local_phase_and_gradient_energy hC hψ grad hK,?_⟩
  intro φ hφ hc
  obtain ⟨L,T,hL,hT,height,absφ⟩ := compact_test_bounds hφ.continuous hc
  have ints {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :=
    weak_test_integrability hH hC (fun i j => (ha i j).continuousOn) bound hψ grad hg hs
  have orig := ints hφ hc
  have cut (ε : ℝ) (he : 0 < ε) : ContDiff ℝ ∞ (axisCutoff ε * φ) ∧ HasCompactSupport (axisCutoff ε * φ) ∧
      ∀ p : Space, radius p.1 ≤ ε → (axisCutoff ε * φ) p = 0 := by
    exact ⟨(axisCutoff_smooth he).mul hφ,hc.mul_left, fun p hp => by simp [axisCutoff_zero he hp]⟩
  constructor
  · intro v
    refine ⟨(orig.1 v).1,(orig.1 v).2,?_⟩
    apply gradient_test_of_cutoff_balance hC hL hT hψ grad hφ hc absφ v
    intro ε he
    obtain ⟨ht,hs,hz⟩ := cut ε he
    have byparts := punctured_gradient_test hψ ht hs he hz v
    have split := split_cutoff (w := fun _ => v) he hφ height (orig.1 v).1 ((ints ht hs).1 v).1
    rw [split] at byparts
    simp only [Pi.mul_apply,mul_assoc] at byparts ⊢
    linarith
  · refine ⟨orig.2,?_⟩
    apply flux_test_of_cutoff_balance hH hC hL.le hT (fun i j => (ha i j).continuousOn) bound hψ grad hφ hc absφ
    intro ε he
    obtain ⟨ht,hs,hz⟩ := cut ε he
    have byparts := punctured_flux_test ha hψ eqn ht hs he hz
    have split := split_cutoff (a := fun _ => 1) (w := constitutiveField A ψ) he hφ height
      (by simpa using orig.2) (by simpa using (ints ht hs).2)
    simp only [one_mul,mul_one,byparts] at split
    linarith

end
end Ericksen.Plane.RadialLift
