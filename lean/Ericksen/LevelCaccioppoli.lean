import Ericksen.LevelFluxIdentity

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private theorem pair_comm (x y : Space) : pairing x y = pairing y x := by simp [pairing,mul_comm]

/-- Completing a square in a symmetric elliptic form. Both scalar weights may have either sign. -/
theorem elliptic_energy_absorption (B : Space →ₗ[ℝ] Space) {lo hi : ℝ} (hlo : 0 < lo)
    (sym : ∀ v w, pairing v (B w) = pairing w (B v))
    (bnd : ∀ v, lo*pairing v v ≤ pairing v (B v) ∧ pairing v (B v) ≤ hi*pairing v v)
    (v g : Space) (η w : ℝ) :
    lo*(η^2*pairing v v) ≤ 2*(η^2*pairing (B v) v + w*(2*η*pairing (B v) g)) +
      4*hi*(w^2*pairing g g) := by
  let z := η • v + (2*w) • g
  have nn := (mul_nonneg hlo.le (pairing_nonneg z)).trans (bnd z).1
  have add (x y v : Space) : pairing (x+y) v = pairing x v + pairing y v := by
    simp only [pairing,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]; ring
  have smul (x v : Space) (a : ℝ) : pairing (a • x) v = a*pairing x v := by
    simp [pairing,Fin.sum_univ_four]; ring
  have ex : pairing z (B z) = η^2*pairing v (B v) + 4*η*w*pairing g (B v) +
      4*w^2*pairing g (B g) := by
    simp only [z,map_add,map_smul,add,smul]
    rw [pair_comm v _,pair_comm g _]
    simp only [add,smul]
    rw [pair_comm (B v) v,pair_comm (B g) v,pair_comm (B g) g,pair_comm (B v) g,sym v g]
    ring
  rw [ex] at nn
  rw [pair_comm (B v) v,pair_comm (B v) g]
  nlinarith only [nn,mul_le_mul_of_nonneg_left (bnd v).1 (sq_nonneg η),
    mul_le_mul_of_nonneg_left (bnd g).2 (show 0 ≤ 4*w^2 by positivity)]

/-- Upper-level Caccioppoli inequality for the actual lifted phase on all of Cartesian space. The test cutoff may meet the axis or take either sign. Applies to any family satisfying the variational inputs. -/
theorem upper_level_caccioppoli_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (k : ℝ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    let f := fun p => if k < u p then η p^2 * pairing (D p) (D p) else 0
    let g := fun p => (max (u p-k) 0)^2 * pairing (G p) (G p)
    Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) := by
  intro u D G f g
  let J := constitutiveField A ψ
  let B := liftedCoefficient A
  let φ := fun p => (η p)^2
  have cs : HasCompactSupport φ := comp.comp_left (g := fun t => t^2) (by norm_num)
  have cf : ContDiff ℝ ∞ φ := reg.pow 2
  have parts := upper_level_flux_identity_of_energy_family (Law := Law) h k cf cs
  let t := fun p => φ p * (if k < u p then 1 else 0) * pairing (J p) (D p)
  let s := fun p => max (u p-k) 0 * pairing (J p) (cartesianGradient φ p)
  obtain ⟨ti,si,eq⟩ := parts
  change Integrable t at ti
  change Integrable s at si
  change (∫ p, t p) + (∫ p, s p) = 0 at eq
  have mD := gradient_aestronglyMeasurable (MeridianEnergyFamily.phase_regular h)
  have mu := scalar_aestronglyMeasurable (MeridianEnergyFamily.phase_regular h).continuousOn
  have loc : LocallyIntegrable (fun p => pairing (D p) (D p)) := locallyIntegrable_iff.mpr
    (fun _ hk => (local_phase_and_gradient_energy (MeridianEnergyFamily.grad_nonneg h) (MeridianEnergyFamily.phase_regular h) (MeridianEnergyFamily.grad_bound h) hk).2)
  have all := loc.integrable_smul_left_of_hasCompactSupport cf.continuous cs
  have m : AEStronglyMeasurable (fun p : Space => if k < u p then (1:ℝ) else 0) volume := by
    have eq' : (fun p : Space => if k < u p then (1:ℝ) else 0) = (fun x : ℝ => if k < x then 1 else 0) ∘ u := rfl
    rw [eq']
    exact ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp_aemeasurable mu.aemeasurable).aestronglyMeasurable
  have fi : Integrable f := by
    have it := all.bdd_mul m ⟨1,fun p => by split_ifs <;> norm_num⟩
    refine it.congr (Eventually.of_forall fun p => ?_)
    dsimp only [f,φ,smul_eq_mul]
    split_ifs <;> simp
  obtain ⟨cg,hg⟩ := compact_test_gradient reg comp
  have pc : Continuous (fun v : Space => pairing v v) := by unfold pairing; fun_prop
  have gi : Integrable g := by
    have int := (upper_level_square_locally_integrable_of_energy_family (Law := Law) h k).integrable_smul_left_of_hasCompactSupport
      (pc.comp cg) (hg.comp_left (g := fun v => pairing v v) (by simp [pairing]))
    simpa only [g,G,u,smul_eq_mul,Function.comp_apply,mul_comm] using int
  have el := MeridianEnergyFamily.elliptic h sym lower
  have ae : ∀ᵐ p : Space, lo*f p ≤ 2*(t p+s p) + (8*H)*g p := by
    filter_upwards [el.bounds] with p ep
    have dη := (reg.differentiable (by simp)).differentiableAt (x := p)
    have gp : pairing (J p) (cartesianGradient φ p) = 2*η p*pairing (J p) (G p) := by
      rw [pairing_gradient_eq_fderiv (dη.pow 2)]
      change fderiv ℝ (fun q => η q ^ 2) p (J p) = 2*η p*pairing (J p) (cartesianGradient η p)
      simp only [pow_two]
      rw [pairing_gradient_eq_fderiv dη,(dη.hasFDerivAt.mul dη.hasFDerivAt).fderiv]
      simp [smul_eq_mul]
      ring
    by_cases active : k < u p
    · have av := elliptic_energy_absorption (B p) hlo ep.1 ep.2 (D p) (G p) (η p) (u p-k)
      simp only [f,t,s,g,φ,if_pos active,mul_one,max_eq_left (sub_nonneg.mpr active.le),gp]
      change lo * _ ≤ 2 * (_ + (u p-k)*(2*η p*pairing (B p (D p)) (G p))) + (8*H)*_
      rw [show J p = B p (D p) from rfl]
      linarith only [av]
    · simp [f,t,s,g,active,max_eq_right (sub_nonpos.mpr (le_of_not_gt active))]
  have cmp := integral_mono_ae (fi.const_mul lo) (((ti.add si).const_mul 2).add (gi.const_mul (8*H))) ae
  simp only [Pi.add_apply] at cmp
  have its : Integrable (fun p => t p + s p) := ti.add si
  rw [integral_add (its.const_mul 2) (gi.const_mul (8*H)), integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add ti si,eq] at cmp
  exact ⟨fi,gi,by simpa using cmp⟩

/-- Upper-level Caccioppoli inequality for the actual lifted phase on all of
Cartesian space. The test cutoff may meet the axis or take either sign. -/
theorem upper_level_caccioppoli {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (k : ℝ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    let f := fun p => if k < u p then η p^2 * pairing (D p) (D p) else 0
    let g := fun p => (max (u p-k) 0)^2 * pairing (G p) (G p)
    Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) :=
  @upper_level_caccioppoli_of_energy_family RegularWeightedEquation inferInstance A ψ H C h lo hlo sym lower k η reg comp

end
end Ericksen.Plane.RadialLift
