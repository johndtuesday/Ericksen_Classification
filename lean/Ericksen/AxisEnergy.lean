import Ericksen.WeightedLiftEquation
import Ericksen.WeightedPhaseMass
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

private theorem radius_nonneg (x : X) : 0 ≤ radius x := Real.sqrt_nonneg _

/-- The chosen Cartesian product norm is the maximum coordinate, hence is
dominated by the Euclidean radius used in the lift. -/
theorem norm_le_radius (x : X) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2
  intro i
  have h := Finset.single_le_sum (f := fun j : Fin 4 => x j ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private theorem norm_cap_moment {R : ℝ} (hR : 0 < R) :
    (∫ x : X, (Iic R).indicator (fun s : ℝ => s⁻¹ ^ 2) ‖x‖) =
      4 * volume.real (Metric.ball (0 : X) 1) * (R ^ 2 / 2) := by
  rw [integral_fun_norm_addHaar]
  have dim : Module.finrank ℝ X = 4 := by simp [X]
  rw [dim]
  have radial : (∫ s in Ioi (0 : ℝ), s ^ (4-1 : ℕ) •
      (Iic R).indicator (fun t : ℝ => t⁻¹ ^ 2) s) = R ^ 2 / 2 := by
    calc
      _ = ∫ s in Ioi (0:ℝ), (Iic R).indicator id s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change 0 < s at hs
        by_cases le : s ≤ R
        · simp only [Set.indicator, Set.mem_Iic, le, if_true, id_eq, Nat.reduceSub, smul_eq_mul]
          field_simp [ne_of_gt hs]
          ring
        · simp [Set.indicator, le]
      _ = ∫ s in Ioc (0:ℝ) R, s := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        rw [inter_comm]
        rfl
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hR.le, integral_id]
        ring
  rw [radial]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- The inverse-square singularity of the four-dimensional transverse norm
is integrable on each bounded ball, including its center. -/
theorem inverse_square_integrableOn {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : X => ‖x‖⁻¹ ^ 2) (Metric.closedBall 0 R) := by
  let f := fun x : X => (Iic R).indicator (fun s : ℝ => s⁻¹ ^ 2) ‖x‖
  have pos : 0 < ∫ x, f x := by
    rw [show (∫ x, f x) = _ from norm_cap_moment hR]
    have hb : 0 < volume.real (Metric.ball (0 : X) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
    positivity
  have hf : Integrable f := Classical.byContradiction fun hn => pos.ne' (integral_undef hn)
  have eq : (Metric.closedBall (0:X) R).indicator (fun x : X => ‖x‖⁻¹ ^ 2) = f := by
    funext x
    by_cases h : ‖x‖ ≤ R <;> simp [f, Set.indicator, Metric.mem_closedBall, dist_zero_right, h]
  exact (integrable_indicator_iff measurableSet_closedBall).mp (eq.symm ▸ hf)

private def coords (p : Space) : P := ![radius p.1, p.2]

private theorem continuous_coords : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_radius.comp continuous_fst
  · exact continuous_snd

private def regular : Set Space := {p | 0 < radius p.1}

private theorem regular_open : IsOpen regular :=
  isOpen_lt continuous_const (continuous_radius.comp continuous_fst)

/-- The whole height axis has zero five-dimensional Lebesgue measure. -/
theorem ae_positive_radius : ∀ᵐ p : Space, 0 < radius p.1 := by
  have hx : ∀ᵐ x : X, x ≠ 0 := by simp [ae_iff]
  change ∀ᵐ p ∂(volume : Measure X).prod (volume : Measure ℝ), _
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hx] with p hp
  exact (norm_pos_iff.mpr hp).trans_le (norm_le_radius p.1)

private theorem ae_measurable_of_regular {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : Space → V} (h : ContinuousOn f regular) :
    AEStronglyMeasurable f volume := by
  have hf := h.aestronglyMeasurable (μ := volume) regular_open.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ p : Space, p ∈ regular from ae_positive_radius)] at hf

private theorem compact_cylinder {K : Set Space} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K, radius p.1 ≤ L ∧ |p.2| ≤ L := by
  obtain ⟨M,hm⟩ := hK.exists_bound_of_continuousOn continuous_coords.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro p hp
  have h := (hm p hp).trans (le_max_left M 1)
  constructor
  · have hx := (norm_le_pi_norm (coords p) (0 : Fin 2)).trans h
    simpa [coords,Real.norm_eq_abs,abs_of_nonneg (radius_nonneg _)] using hx
  · exact (norm_le_pi_norm (coords p) (1 : Fin 2)).trans h

/-- A compact cylinder in four transverse dimensions and height has finite
inverse-square radial mass. This uses product Lebesgue measure, not a measure
postulated on the half-plane. -/
theorem inverse_radius_square_locally {K : Set Space} (hK : IsCompact K) :
    IntegrableOn (fun p : Space => (radius p.1)⁻¹ ^ 2) K := by
  obtain ⟨L,hL,bound⟩ := compact_cylinder hK
  let B := Metric.closedBall (0 : X) L
  let I := Icc (-L) L
  have hz : IntegrableOn (fun _ : ℝ => (1:ℝ)) I := integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have major : IntegrableOn (fun p : Space => ‖p.1‖⁻¹ ^ 2) (B ×ˢ I) := by
    simpa [B,I,Measure.volume_eq_prod,Measure.prod_restrict] using (inverse_square_integrableOn hL).mul_prod hz
  have sub : K ⊆ B ×ˢ I := by
    intro p hp
    exact ⟨Metric.mem_closedBall.mpr (by simpa using (norm_le_radius p.1).trans (bound p hp).1),
      abs_le.mp (bound p hp).2⟩
  apply (major.mono_set sub).mono'
  · exact (((continuous_radius.comp continuous_fst).measurable.inv.pow_const 2).aestronglyMeasurable).restrict
  filter_upwards [ae_restrict_of_ae (μ := volume) ae_positive_radius] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have nx : 0 < ‖p.1‖ := by
    apply norm_pos_iff.mpr
    intro hz
    simp [hz,radius] at hp
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ nx (norm_le_radius p.1)) 2

private theorem reg_scalar {ψ : P → ℝ} (h : ContinuousOn ψ {y | 0 < y 0}) :
    ContinuousOn (scalarLift ψ) regular :=
  h.comp continuous_coords.continuousOn (fun _ hp => hp)

private theorem reg_gradient {ψ : P → ℝ} (h : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) :
    ContinuousOn (cartesianGradient (scalarLift ψ)) regular := by
  let U : Set P := {y | 0 < y 0}
  have op : IsOpen U := isOpen_lt continuous_const (continuous_apply _)
  have coord (j : Fin 2) : ContinuousOn
      (fun p : Space => fderiv ℝ ψ (coords p) (basisVector j)) regular :=
    ((h.continuousOn_fderiv_of_isOpen op (by norm_num)).clm_apply continuousOn_const).comp
      continuous_coords.continuousOn (fun _ hp => hp)
  have dirs (i : Fin 4) : ContinuousOn (fun p : Space => direction p.1 i) regular :=
    ((continuous_apply i).comp continuous_fst).continuousOn.div
      (continuous_radius.comp continuous_fst).continuousOn (fun _ hp => ne_of_gt hp)
  apply ContinuousOn.congr (f := fun p : Space =>
    ((fun i => direction p.1 i * fderiv ℝ ψ (coords p) (basisVector 0)),
     fderiv ℝ ψ (coords p) (basisVector 1)))
  · exact ((continuousOn_pi.mpr fun i => (dirs i).mul (coord 0)).prodMk (coord 1))
  · intro p hp
    exact scalar_gradient _ _ _ hp ((h.contDiffAt (op.mem_nhds hp)).differentiableAt (by norm_num))

private theorem continuous_pairing_self : Continuous (fun v : Space => pairing v v) := by
  unfold pairing
  fun_prop

/-- The first conjunct of the weak-axis obligation, for the actual lifted
phase and its coordinate gradient on every compact subset of five-space.
Neither a PDE nor bounds on the coefficient matrix are required. -/
theorem local_phase_and_gradient_energy {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {K : Set Space} (hK : IsCompact K) :
    IntegrableOn (fun p => scalarLift ψ p ^ 2) K ∧
    IntegrableOn (fun p => pairing (cartesianGradient (scalarLift ψ) p)
      (cartesianGradient (scalarLift ψ) p)) K := by
  obtain ⟨L,hL,bound⟩ := compact_cylinder hK
  let a := ψ ![L,0]
  have weight := inverse_radius_square_locally hK
  have op : IsOpen {y : P | 0 < y 0} := isOpen_lt continuous_const (continuous_apply _)
  constructor
  · have base : IntegrableOn (fun _ : Space => 2*a^2) K := integrableOn_const.mpr (Or.inr hK.measure_lt_top)
    have major := (weight.const_mul (2*(C*L)^2)).add base
    apply major.mono' (ae_measurable_of_regular ((reg_scalar hψ.continuousOn).pow 2)).restrict
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae ae_positive_radius] with p hp hr
    have b := weighted_phase_square_le hC (hψ.differentiableOn (by norm_num)) grad hr
      (bound p hp).1 (bound p hp).2
    have ds : (scalarLift ψ p - a)^2 ≤ (C*L)^2 * (radius p.1)⁻¹^2 := by
      change (ψ ![radius p.1,p.2] - ψ ![L,0])^2 ≤ _
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hr)]
      apply (mul_le_mul_right hr).mp
      convert b using 1
      ring
    change ‖scalarLift ψ p ^ 2‖ ≤ 2*(C*L)^2 * (radius p.1)⁻¹^2 + 2*a^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (scalarLift ψ p - 2*a)]
  · have major := weight.const_mul (C^2)
    apply major.mono' (ae_measurable_of_regular
      (continuous_pairing_self.comp_continuousOn (reg_gradient hψ))).restrict
    filter_upwards [ae_restrict_of_ae (μ := volume) ae_positive_radius] with p hp
    have eq := lifted_gradient_square ψ p.1 p.2 hp
      ((hψ.contDiffAt (op.mem_nhds hp)).differentiableAt (by norm_num))
    dsimp only at eq
    change ‖pairing (cartesianGradient (scalarLift ψ) (p.1,p.2)) (cartesianGradient (scalarLift ψ) (p.1,p.2))‖ ≤ _
    rw [eq, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simpa [coords,div_pow, div_eq_mul_inv, inv_pow,mul_pow] using grad (coords p) hp

private theorem regular_flux {ψ : P → ℝ} {A : P → Fin 2 → Fin 2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0}) :
    ContinuousOn (constitutiveField A ψ) regular := by
  have entries (i j : Fin 2) : ContinuousOn (fun p : Space => A (coords p) i j) regular :=
    (ha i j).comp continuous_coords.continuousOn (fun _ hp => hp)
  have dirs (i : Fin 4) : ContinuousOn (fun p : Space => direction p.1 i) regular :=
    ((continuous_apply i).comp continuous_fst).continuousOn.div
      (continuous_radius.comp continuous_fst).continuousOn (fun _ hp => ne_of_gt hp)
  have D := reg_gradient hψ
  have vi (i : Fin 4) := (continuous_apply i).comp_continuousOn (continuous_fst.comp_continuousOn D)
  have vz := continuous_snd.comp_continuousOn D
  exact (continuousOn_pi.mpr fun i =>
    ((entries 0 0).mul (vi i)).add (((entries 0 1).mul vz).mul (dirs i))).prodMk
    (((entries 1 0).mul (continuousOn_finset_sum _ fun i _ => (dirs i).mul (vi i))).add
      ((entries 1 1).mul vz))

theorem scalar_aestronglyMeasurable {ψ : P → ℝ} (h : ContinuousOn ψ {y | 0 < y 0}) :
    AEStronglyMeasurable (scalarLift ψ) volume := ae_measurable_of_regular (reg_scalar h)

theorem gradient_aestronglyMeasurable {ψ : P → ℝ} (h : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) :
    AEStronglyMeasurable (cartesianGradient (scalarLift ψ)) volume := ae_measurable_of_regular (reg_gradient h)

theorem flux_aestronglyMeasurable {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (h : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0}) :
    AEStronglyMeasurable (constitutiveField A ψ) volume := ae_measurable_of_regular (regular_flux h ha)

/-- The actual constitutive flux has locally finite quadratic mass even when
the bounded coefficients have no specified trace at the axis. -/
theorem local_flux_energy {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C : ℝ}
    (hH : 0 ≤ H) (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {K : Set Space} (hK : IsCompact K) :
    IntegrableOn (fun p => pairing (constitutiveField A ψ p) (constitutiveField A ψ p)) K := by
  have op : IsOpen {y : P | 0 < y 0} := isOpen_lt continuous_const (continuous_apply _)
  have major := (inverse_radius_square_locally hK).const_mul (4*H^2*C^2)
  apply major.mono' (ae_measurable_of_regular
    (continuous_pairing_self.comp_continuousOn (regular_flux hψ ha))).restrict
  filter_upwards [ae_restrict_of_ae ae_positive_radius] with p hp
  have bound' := lifted_flux_square_bound A ψ p.1 p.2 hp
    ((hψ.contDiffAt (op.mem_nhds hp)).differentiableAt (by norm_num)) hH (bound _ hp) grad
  have nn (v : Space) : 0 ≤ pairing v v :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v.1 i)) (mul_self_nonneg _)
  change ‖pairing (constitutiveField A ψ p) (constitutiveField A ψ p)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (nn _)]
  simpa [div_eq_mul_inv,mul_pow,mul_assoc] using bound'

end
end Ericksen.Plane.RadialLift
