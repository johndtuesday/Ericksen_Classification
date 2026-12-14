import Ericksen.LogEnergy
import Ericksen.NestedLevelMass

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- All translated Euclidean five-balls have the same Cartesian volume at a
given radius. The volume here is for the physical Euclidean length. -/
theorem ellipticBall_volume (c : Space) {R : ℝ} (hR : 0 < R) :
    volume.real (ellipticBall c R) = volume.real (fiveBall 1)*R^5 := by
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have same : ellipticBall c R = (fun p : Space => p + -c) ⁻¹' fiveBall R := by
    ext p
    change fiveLength (p-c) < R ↔ p + -c ∈ fiveBall R
    rw [mem_fiveBall_iff_length hR,sub_eq_add_neg]
  rw [same,measureReal_def,measure_preimage_add_right]
  exact fiveBall_volume hR

/-- Squared Cartesian gradient of the log of a regularized shift at every
differentiability point at which the shifted argument is positive. -/
theorem shifted_log_gradient_sq {u : Space → ℝ} {p : Space} (du : DifferentiableAt ℝ u p)
    (a δ : ℝ) (pos : 0 < u p-a+δ) :
    let G := cartesianGradient (fun q => Real.log (u q-a+δ)) p
    pairing G G = pairing (cartesianGradient u p) (cartesianGradient u p)/(u p-a+δ)^2 := by
  intro G
  let D := cartesianGradient u p
  let t := u p-a+δ
  let v := fun q => Real.log (u q-a+δ)
  have logDer := (Real.hasDerivAt_log pos.ne').comp_hasFDerivAt p ((du.hasFDerivAt.sub_const a).add_const δ)
  change HasFDerivAt v (t⁻¹ • fderiv ℝ u p) p at logDer
  have chain (w : Space) : pairing w G = t⁻¹*pairing w D := by
    rw [show pairing w G = fderiv ℝ v p w from pairing_gradient_eq_fderiv logDer.differentiableAt w,
      logDer.fderiv,show pairing w D = fderiv ℝ u p w from pairing_gradient_eq_fderiv du w]
    rfl
  have swap : pairing G D = pairing D G := by simp [pairing,mul_comm]
  change pairing G G = pairing D D /t^2
  rw [chain G,swap,chain D,div_eq_mul_inv,←inv_pow]
  ring

private theorem ball_meas (c : Space) (R : ℝ) : MeasurableSet (ellipticBall c R) := by
  apply IsOpen.measurableSet
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

/-- Logarithmic Caccioppoli estimate on arbitrary translated concentric Euclidean balls. The lower bound for the unregularized shift is local to the outer ball. The integrand is the actual squared gradient of the log. Applies to any family satisfying the variational inputs. -/
theorem concentric_log_energy_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A ψ H C}, Law A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r R : ℝ), 0 < r → r < R →
      let u := scalarLift ψ
      let G := cartesianGradient (fun p => Real.log (u p-a+δ))
      let e := fun p => pairing (G p) (G p)
      (∀ᵐ p : Space, p ∈ ellipticBall c R → a ≤ u p) →
      IntegrableOn e (ellipticBall c r) ∧
      lo*(∫ p in ellipticBall c r, e p) ≤ 8*H*K/(R-r)^2 * volume.real (ellipticBall c R) := by
  obtain ⟨K,hK,cuts⟩ := supported_elliptic_ball_cutoffs
  refine ⟨K,hK,?_⟩
  intro A ψ H C h lo hlo sym lower a δ hδ c r R hr hR u G e nonneg
  obtain ⟨η,reg,comp,supp,one,grad⟩ := cuts c r R hr hR
  let D := cartesianGradient u
  let f := fun p => η p^2 * pairing (D p) (D p)/(u p-a+δ)^2
  let g := fun p => pairing (cartesianGradient η p) (cartesianGradient η p)
  obtain ⟨fi,eng⟩ := lifted_log_energy_of_energy_family (Law := Law) h hlo sym lower a hδ reg comp
    (nonneg.mono fun p hp hx => hp (supp hx))
  change Integrable f at fi
  change lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) at eng
  have eq : f =ᵐ[volume.restrict (ellipticBall c r)] e := by
    apply (ae_restrict_iff' (ball_meas c r)).mpr
    filter_upwards [ae_positive_radius,nonneg] with p hp hpos mem
    have pos := hpos (lt_trans mem hR)
    have der := (scalarLift_contDiffAt_regular (MeridianEnergyFamily.phase_regular h) hp).differentiableAt le_rfl
    have chain := shifted_log_gradient_sq der a δ (by dsimp [u] at pos; linarith)
    simpa only [f,one p mem,one_pow,one_mul] using chain.symm
  let b := K/(R-r)^2
  let outer := ellipticBall c R
  have constant : IntegrableOn (fun _ : Space => b) outer :=
    integrableOn_ellipticBall (locallyIntegrable_const b) c (hr.trans hR)
  obtain ⟨cg,hg⟩ := compact_test_gradient reg comp
  have pc : Continuous (fun v : Space => pairing v v) := by unfold pairing; fun_prop
  have gi : Integrable g := (pc.comp cg).integrable_of_hasCompactSupport
    (hg.comp_left (g := fun v => pairing v v) (by simp [pairing]))
  have ig : (∫ p, g p) ≤ volume.real outer*b := by
    have cmp := integral_mono gi ((integrable_indicator_iff (ball_meas c R)).mpr constant)
      (show ∀ p, g p ≤ outer.indicator (fun _ => b) p from fun p => by
        simpa only [g,outer,b,Set.indicator_apply] using grad p)
    simpa only [integral_indicator (ball_meas c R),setIntegral_const,smul_eq_mul] using cmp
  refine ⟨fi.integrableOn.congr eq,?_⟩
  rw [←integral_congr_ae eq]
  calc
    _ ≤ lo*(∫ p, f p) := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral fi (Eventually.of_forall fun p =>
        div_nonneg (mul_nonneg (sq_nonneg _) (pairing_nonneg _)) (sq_nonneg _))) hlo.le
    _ ≤ 8*H*(volume.real outer*b) := eng.trans (mul_le_mul_of_nonneg_left ig (mul_nonneg (by norm_num) (MeridianEnergyFamily.coeff_nonneg h)))
    _ = _ := by dsimp [b,outer]; ring

/-- Logarithmic Caccioppoli estimate on arbitrary translated concentric
Euclidean balls. The lower bound for the unregularized shift is local to the
outer ball. The integrand is the actual squared gradient of the log. -/
theorem concentric_log_energy :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A ψ H C}, RegularWeightedEquation A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r R : ℝ), 0 < r → r < R →
      let u := scalarLift ψ
      let G := cartesianGradient (fun p => Real.log (u p-a+δ))
      let e := fun p => pairing (G p) (G p)
      (∀ᵐ p : Space, p ∈ ellipticBall c R → a ≤ u p) →
      IntegrableOn e (ellipticBall c r) ∧
      lo*(∫ p in ellipticBall c r, e p) ≤ 8*H*K/(R-r)^2 * volume.real (ellipticBall c R) :=
  @concentric_log_energy_of_energy_family RegularWeightedEquation inferInstance

/-- The average squared logarithmic gradient on a half-radius ball times the radius squared has one bound at fixed ellipticity, for every admissible lift, regularization, shift, center and radius. Applies to any family satisfying the variational inputs. -/
theorem scaled_log_gradient_mean_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, Law A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r : ℝ), 0 < r →
      let u := scalarLift ψ
      let G := cartesianGradient (fun p => Real.log (u p-a+δ))
      let e := fun p => pairing (G p) (G p)
      (∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → a ≤ u p) →
      IntegrableOn e (ellipticBall c r) ∧
      r^2*(∫ p in ellipticBall c r, e p)/volume.real (ellipticBall c r) ≤ M := by
  obtain ⟨K,hK,energy⟩ := concentric_log_energy_of_energy_family (Law := Law)
  refine ⟨256*H*K/lo,by positivity,?_⟩
  intro A ψ C h sym lower a δ hδ c r hr u G e nonneg
  obtain ⟨int,bound⟩ := energy h hlo sym lower a δ hδ c r (2*r) hr (by linarith) nonneg
  refine ⟨int,?_⟩
  have rad : 0 < 2*r := by positivity
  have vol : 0 < volume.real (fiveBall 1) := fiveBall_unit_volume_pos
  rw [ellipticBall_volume c hr]
  rw [ellipticBall_volume c rad,show 2*r-r=r by ring] at bound
  change lo*(∫ p in ellipticBall c r, e p) ≤ _ at bound
  rw [div_le_div_iff₀ (mul_pos vol (pow_pos hr _)) hlo]
  have factor : 8*H*K/r^2 * (volume.real (fiveBall 1)*(2*r)^5) =
      (8*H*K*(volume.real (fiveBall 1)*(2*r)^5))/r^2 := by ring
  rw [factor,le_div_iff₀ (sq_pos_of_pos hr)] at bound
  nlinarith only [bound]

/-- The average squared logarithmic gradient on a half-radius ball times
the radius squared has one bound at fixed ellipticity, for every admissible
lift, regularization, shift, center and radius. -/
theorem scaled_log_gradient_mean (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, RegularWeightedEquation A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (a δ : ℝ), 0 < δ → ∀ (c : Space) (r : ℝ), 0 < r →
      let u := scalarLift ψ
      let G := cartesianGradient (fun p => Real.log (u p-a+δ))
      let e := fun p => pairing (G p) (G p)
      (∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → a ≤ u p) →
      IntegrableOn e (ellipticBall c r) ∧
      r^2*(∫ p in ellipticBall c r, e p)/volume.real (ellipticBall c r) ≤ M :=
  @scaled_log_gradient_mean_of_energy_family RegularWeightedEquation inferInstance lo H hlo hH

end
end Ericksen.Plane.RadialLift
