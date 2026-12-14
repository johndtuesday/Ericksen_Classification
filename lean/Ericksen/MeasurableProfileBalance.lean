import Ericksen.WeakMeridianTests

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff
noncomputable section

/-- A bounded C¹ profile of the phase is an admissible nonlinear test for
a measurable mobility. The weak equation is given only off the axis.
The shell error vanishes without differentiating any coefficient. -/
theorem measurable_profile_balance {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : measurableLiftEntries A) (hH : 0≤H) (hC : 0≤C)
    (entries : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    (weak : puncturedMeridianBalance A ψ)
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
  have eJ := fun (K : Set Space) (hk : IsCompact K)=>measurable_flux_local_energy meas hH entries reg grad hk
  have mJ := measurable_radial_flux meas reg
  have energy := locally_integrable_energy_pair mJ (gradient_aestronglyMeasurable reg) eJ
    (fun _ hk=>(local_phase_and_gradient_energy hC reg grad hk).2)
  have mu := scalar_aestronglyMeasurable reg.continuousOn
  have it : Integrable (fun p => φ p * e p) :=
    energy.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have i1 := it.bdd_mul ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable mu) ⟨N,fun x => slope (u x)⟩
  have i2 := locally_square_flux_test mJ eJ (hφ.of_le (by simp)) hc
  have fi : Integrable f := by simpa only [f,mul_left_comm,mul_assoc] using i1
  have gi : Integrable g := i2.bdd_mul (hF.continuous.comp_aestronglyMeasurable mu) ⟨M,fun x => bound (u x)⟩
  refine ⟨fi,gi,?_⟩
  obtain ⟨L,T,hL,hT,height,testBound⟩ := compact_test_bounds hφ.continuous hc
  let a := fun p => φ p * F (u p)
  have aBound (p : Space) : |a p| ≤ T*M := (abs_mul ..).le.trans (mul_le_mul (testBound p) (bound _) (abs_nonneg _) hT)
  have hM : 0 ≤ M := (abs_nonneg _).trans (bound 0)
  have limitErr := cutoff_flux_tendsto A ψ hH hC hL.le (mul_nonneg hT hM)
    entries (reg.differentiableOn (by norm_num)) grad a aBound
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
        ((hφ.of_le (by simp)).contDiffAt.mul (hF.contDiffAt.comp p (scalarLift_contDiffAt_regular reg hp)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have cr : Continuous (fun q : Space => radius q.1) := by unfold radius; fun_prop
      filter_upwards [cr.continuousAt.eventually_lt continuousAt_const ((le_of_not_gt hp).trans_lt ep)] with q hq
      simp [t,axisCutoff_zero ep hq.le]
  have tc : HasCompactSupport t :=
    HasCompactSupport.mul_left (HasCompactSupport.mul_right hc (f' := fun p => F (u p)))
  have tz (p : Space) (hp : radius p.1 ≤ ε) : t p = 0 := by simp [t,axisCutoff_zero ep hp]
  have ti:=locally_square_flux_test mJ eJ ts tc
  have zero:=weak t ts tc ε ep tz
  let err := fun p => a p * pairing (J p) (cartesianGradient (axisCutoff ε) p)
  let b := fun p => axisCutoff ε p * (f p + g p)
  have bi : Integrable b := cutoff_mul_integrable (fi.add gi) ep
  have prod : (fun p => pairing (J p) (cartesianGradient t p)) =ᵐ[volume] fun p => b p + err p := by
    filter_upwards [ae_positive_radius] with p hp
    have du := (scalarLift_contDiffAt_regular reg hp).differentiableAt le_rfl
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
end Ericksen.Variable
