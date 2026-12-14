import Ericksen.ReciprocalTest
import Ericksen.LevelCaccioppoli

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Logarithmic Caccioppoli estimate for every positive regularization of a locally nonnegative shift. Nonnegativity is needed only almost everywhere on the topological support of the cutoff, which may meet the axis. Applies to any family satisfying the variational inputs. -/
theorem lifted_log_energy_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    (∀ᵐ p : Space, p ∈ tsupport η → a ≤ u p) →
      let f := fun p => η p^2 * pairing (D p) (D p) / (u p-a+δ)^2
      Integrable f ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, pairing (G p) (G p)) := by
  intro u D G nonneg f
  obtain ⟨F,regF,valF,slopeF,active⟩ := shifted_reciprocal_test a hδ
  let φ := fun p => η p^2
  have regφ : ContDiff ℝ ∞ φ := reg.pow 2
  have compφ : HasCompactSupport φ := comp.comp_left (g := fun t => t^2) (by norm_num)
  let J := constitutiveField A ψ
  let t := fun p => φ p * deriv F (u p) * pairing (J p) (D p)
  let s := fun p => F (u p) * pairing (J p) (cartesianGradient φ p)
  obtain ⟨ti,si,flux⟩ := MeridianEnergyFamily.profile h regφ compφ regF valF slopeF
  change Integrable t at ti
  change Integrable s at si
  change (∫ p, t p) + (∫ p, s p) = 0 at flux
  have identity : f =ᵐ[volume] fun p => φ p*pairing (D p) (D p)*(F (u p))^2 := by
    filter_upwards [nonneg] with p hp
    by_cases mem : p ∈ tsupport η
    · rw [(active _ (hp mem)).1]
      simp only [f,φ,div_pow,one_pow,div_eq_mul_inv,one_mul,inv_pow]
    · simp [f,φ,image_eq_zero_of_nmem_tsupport mem]
  have loc : LocallyIntegrable (fun p => pairing (D p) (D p)) := locallyIntegrable_iff.mpr
    (fun _ hk => (local_phase_and_gradient_energy (MeridianEnergyFamily.grad_nonneg h) (MeridianEnergyFamily.phase_regular h) (MeridianEnergyFamily.grad_bound h) hk).2)
  have intφ : Integrable (fun p => φ p * pairing (D p) (D p)) :=
    loc.integrable_smul_left_of_hasCompactSupport regφ.continuous compφ
  have mu := scalar_aestronglyMeasurable (MeridianEnergyFamily.phase_regular h).continuousOn
  have mf := (regF.continuous.comp_aestronglyMeasurable mu).pow 2
  have bounded (p : Space) : |(F (u p))^2| ≤ (2/δ)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (valF (u p)) 2
  have fi : Integrable f := by
    apply (intφ.bdd_mul mf ⟨(2/δ)^2,bounded⟩).congr
    filter_upwards [identity] with p repr
    rw [repr]
    exact mul_comm _ _
  obtain ⟨cg,hg⟩ := compact_test_gradient reg comp
  have pc : Continuous (fun v : Space => pairing v v) := by unfold pairing; fun_prop
  let g := fun p => pairing (G p) (G p)
  have gi : Integrable g := (pc.comp cg).integrable_of_hasCompactSupport
    (hg.comp_left (g := fun v => pairing v v) (by simp [pairing]))
  have el := MeridianEnergyFamily.elliptic h sym lower
  have bounds : ∀ᵐ p : Space, lo*f p ≤ (-2)*(t p+s p) + (8*H)*g p := by
    filter_upwards [el.bounds,nonneg,identity] with p ep hp repr
    have dη := (reg.differentiable (by simp)).differentiableAt (x := p)
    have chain : pairing (J p) (cartesianGradient φ p) = 2*η p*pairing (J p) (G p) := by
      rw [pairing_gradient_eq_fderiv (dη.pow 2)]
      change fderiv ℝ (fun q => η q ^ 2) p (J p) = 2*η p*pairing (J p) (cartesianGradient η p)
      simp only [pow_two]
      rw [pairing_gradient_eq_fderiv dη,(dη.hasFDerivAt.mul dη.hasFDerivAt).fderiv]
      simp [smul_eq_mul]
      ring
    rw [repr]
    dsimp only [t,s,g,φ]
    rw [chain]
    by_cases mem : p ∈ tsupport η
    · rw [(active _ (hp mem)).2]
      have est := elliptic_energy_absorption (liftedCoefficient A p) hlo ep.1 ep.2
        (D p) (G p) (η p * F (u p)) (-1)
      change lo * _ ≤ 2 * (_ + _ * (2 * _ * pairing (J p) (G p))) + 4*(2*H)*_ at est
      rw [show (liftedCoefficient A p) (D p) = J p from rfl] at est
      linarith only [est]
    · simp [image_eq_zero_of_nmem_tsupport mem]
      exact mul_nonneg (mul_nonneg (by norm_num) (MeridianEnergyFamily.coeff_nonneg h)) (pairing_nonneg _)
  have cmp := integral_mono_ae (fi.const_mul lo) (((ti.add si).const_mul (-2)).add (gi.const_mul (8*H))) bounds
  simp only [Pi.add_apply] at cmp
  have its : Integrable (fun p => t p+s p) := ti.add si
  rw [integral_add (its.const_mul (-2)) (gi.const_mul (8*H)),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add ti si,flux] at cmp
  exact ⟨fi,by simpa [g] using cmp⟩

/-- Logarithmic Caccioppoli estimate for every positive regularization of a
locally nonnegative shift. Nonnegativity is needed only almost everywhere on
the topological support of the cutoff, which may meet the axis. -/
theorem lifted_log_energy {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    (∀ᵐ p : Space, p ∈ tsupport η → a ≤ u p) →
      let f := fun p => η p^2 * pairing (D p) (D p) / (u p-a+δ)^2
      Integrable f ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, pairing (G p) (G p)) :=
  @lifted_log_energy_of_energy_family RegularWeightedEquation inferInstance A ψ H C h lo hlo sym lower a δ hδ η reg comp

end
end Ericksen.Plane.RadialLift
