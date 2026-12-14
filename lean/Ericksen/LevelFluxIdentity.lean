import Ericksen.MeridianEnergyFamily
import Ericksen.UpperLevelProfile

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- The level-square mass is locally integrable. Applies to any family satisfying the variational inputs. -/
theorem upper_level_square_locally_integrable_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C) (k : ℝ) :
    LocallyIntegrable (fun p => (max (scalarLift ψ p-k) 0)^2) := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have hu := (local_phase_and_gradient_energy (MeridianEnergyFamily.grad_nonneg h) (MeridianEnergyFamily.phase_regular h) (MeridianEnergyFamily.grad_bound h) hk).1
  have hc : IntegrableOn (fun _ : Space => 2*k^2) K := integrableOn_const.mpr (.inr hk.measure_lt_top)
  have mu := scalar_aestronglyMeasurable (MeridianEnergyFamily.phase_regular h).continuousOn
  apply ((hu.const_mul 2).add hc).mono'
    ((((mu.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const).pow 2).restrict)
  filter_upwards with p
  let t := scalarLift ψ p
  change |(max (t-k) 0)^2| ≤ 2*t^2 + 2*k^2
  rw [abs_of_nonneg (sq_nonneg _)]
  rcases le_total (t-k) 0 with le | le
  · rw [max_eq_right le]; nlinarith [sq_nonneg t,sq_nonneg k]
  · rw [max_eq_left le]; nlinarith [sq_nonneg (t+k)]

theorem upper_level_square_locally_integrable {A ψ H C} (h : RegularWeightedEquation A ψ H C) (k : ℝ) :
    LocallyIntegrable (fun p => (max (scalarLift ψ p-k) 0)^2) :=
  @upper_level_square_locally_integrable_of_energy_family RegularWeightedEquation inferInstance A ψ H C h k

private theorem level_cross_integrable_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C) (k : ℝ)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => max (scalarLift ψ p-k) 0 *
      |pairing (constitutiveField A ψ p) (cartesianGradient φ p)|) := by
  let J := constitutiveField A ψ
  let G := cartesianGradient φ
  let w := fun p => max (scalarLift ψ p-k) 0
  let K := tsupport G
  obtain ⟨cG,sG⟩ := compact_test_gradient hφ hc
  have hk : IsCompact K := sG
  have cp : Continuous (fun p : Space × Space => pairing p.1 p.2) := by unfold pairing; fun_prop
  have cg := cp.comp (cG.prodMk cG)
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn cg.continuousOn
  have mJ := MeridianEnergyFamily.flux_meas h
  have mw := ((scalar_aestronglyMeasurable (MeridianEnergyFamily.phase_regular h).continuousOn).sub
    (aestronglyMeasurable_const (b := k))).sup (aestronglyMeasurable_const (b := (0:ℝ)))
  have iw := locallyIntegrable_iff.mp (upper_level_square_locally_integrable_of_energy_family (Law := Law) h k) K hk
  have ij := MeridianEnergyFamily.flux_energy h hk
  have ma := cp.comp_aestronglyMeasurable (mJ.prodMk cG.aestronglyMeasurable)
  have ii : IntegrableOn (fun p => w p * |pairing (J p) (G p)|) K := by
    apply (iw.add (ij.const_mul M)).mono' (mw.mul (continuous_abs.comp_aestronglyMeasurable ma)).restrict
    filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
    have b := (le_abs_self (pairing (G p) (G p))).trans (hm p hp)
    have s := (pairing_sq_le (J p) (G p)).trans (mul_le_mul_of_nonneg_left b (pairing_nonneg _))
    have nn : 0 ≤ w p := le_max_right .. 
    change abs (w p * |pairing (J p) (G p)|) ≤ w p^2 + M*pairing (J p) (J p)
    rw [abs_of_nonneg (mul_nonneg nn (abs_nonneg _))]
    nlinarith [sq_abs (pairing (J p) (G p)),sq_nonneg (w p - |pairing (J p) (G p)|)]
  have ind : K.indicator (fun p => w p * |pairing (J p) (G p)|) = fun p => w p * |pairing (J p) (G p)| := by
    apply indicator_eq_self.mpr
    apply Function.support_subset_iff'.mpr
    intro p hp
    simp [image_eq_zero_of_nmem_tsupport hp,pairing]
  simpa only [ind] using ii.integrable_indicator hk.measurableSet

/-- The positive-part test holds on the whole Cartesian space for every level, including levels whose level set could have positive measure. Applies to any family satisfying the variational inputs. -/
theorem upper_level_flux_identity_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C) (k : ℝ)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let u := scalarLift ψ
    let J := constitutiveField A ψ
    let e := fun p => pairing (J p) (cartesianGradient u p)
    let f := fun p => φ p * (if k < u p then 1 else 0) * e p
    let g := fun p => max (u p-k) 0 * pairing (J p) (cartesianGradient φ p)
    Integrable f ∧ Integrable g ∧ (∫ p, f p) + (∫ p, g p) = 0 := by
  intro u J e f g
  obtain ⟨F,reg,bds,lim⟩ := upper_level_approximation
  let s := fun n (p : Space) => φ p * deriv (F n) (u p-k) * e p
  let t := fun n (p : Space) => F n (u p-k)*pairing (J p) (cartesianGradient φ p)
  have parts (n : ℕ) : Integrable (s n) ∧ Integrable (t n) ∧ (∫ p, s n p) + (∫ p, t n p) = 0 := by
    let Fk := fun z => F n (z-k)
    have ck : ContDiff ℝ 1 Fk := (reg n).comp (contDiff_id.sub contDiff_const)
    have dk (z : ℝ) : deriv Fk z = deriv (F n) (z-k) := by
      simpa [Fk] using (((reg n).differentiable le_rfl (z-k)).hasDerivAt.comp z
        ((hasDerivAt_id z).sub_const k)).deriv
    simpa only [dk] using MeridianEnergyFamily.profile h hφ hc ck
      (fun z => (bds n (z-k)).1) (fun z => (dk z).symm ▸ (bds n (z-k)).2.2)
  have d1 : Integrable (fun p => |φ p * e p|) :=
    ((MeridianEnergyFamily.energy_integrable h).integrable_smul_left_of_hasCompactSupport hφ.continuous hc).abs
  have d2 := level_cross_integrable_of_energy_family (Law := Law) h k hφ hc
  have s_lim (p : Space) : Tendsto (fun n => s n p) atTop (𝓝 (f p)) := by
    simpa only [s,f,sub_pos] using ((tendsto_const_nhds (x := φ p)).mul (lim (u p-k)).2).mul_const (e p)
  have t_lim (p : Space) : Tendsto (fun n => t n p) atTop (𝓝 (g p)) :=
    (lim (u p-k)).1.mul_const _
  have bound_s n (p : Space) : ‖s n p‖ ≤ |φ p*e p| := by
    rw [Real.norm_eq_abs,show s n p = deriv (F n) (u p-k)*(φ p*e p) by dsimp [s]; ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bds n (u p-k)).2.2
  have bound_t n (p : Space) : ‖t n p‖ ≤ max (u p-k) 0 * |pairing (J p) (cartesianGradient φ p)| := by
    rw [Real.norm_eq_abs,show t n p = _ from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_right (bds n (u p-k)).2.1 (abs_nonneg _)
  have is : Integrable f := ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (parts n).1.aestronglyMeasurable) (Eventually.of_forall s_lim),
    hasFiniteIntegral_of_dominated_convergence d1.hasFiniteIntegral (fun n => Eventually.of_forall (bound_s n)) (Eventually.of_forall s_lim)⟩
  have it : Integrable g := ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (parts n).2.1.aestronglyMeasurable) (Eventually.of_forall t_lim),
    hasFiniteIntegral_of_dominated_convergence d2.hasFiniteIntegral (fun n => Eventually.of_forall (bound_t n)) (Eventually.of_forall t_lim)⟩
  have a := tendsto_integral_of_dominated_convergence _ (fun n => (parts n).1.aestronglyMeasurable)
    d1 (fun n => Eventually.of_forall (bound_s n)) (Eventually.of_forall s_lim)
  have b := tendsto_integral_of_dominated_convergence _ (fun n => (parts n).2.1.aestronglyMeasurable)
    d2 (fun n => Eventually.of_forall (bound_t n)) (Eventually.of_forall t_lim)
  exact ⟨is,it,tendsto_nhds_unique (a.add b) (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (parts n).2.2.symm)))⟩

/-- The positive-part test holds on the whole Cartesian space for every level,
including levels whose level set could have positive measure. -/
theorem upper_level_flux_identity {A ψ H C} (h : RegularWeightedEquation A ψ H C) (k : ℝ)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let u := scalarLift ψ
    let J := constitutiveField A ψ
    let e := fun p => pairing (J p) (cartesianGradient u p)
    let f := fun p => φ p * (if k < u p then 1 else 0) * e p
    let g := fun p => max (u p-k) 0 * pairing (J p) (cartesianGradient φ p)
    Integrable f ∧ Integrable g ∧ (∫ p, f p) + (∫ p, g p) = 0 :=
  @upper_level_flux_identity_of_energy_family RegularWeightedEquation inferInstance A ψ H C h k φ hφ hc

end
end Ericksen.Plane.RadialLift
