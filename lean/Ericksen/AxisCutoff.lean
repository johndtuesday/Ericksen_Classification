import Ericksen.AxisShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Smooth cutoff that turns on between transverse radii ε and 2ε. -/
def axisCutoff (ε : ℝ) (p : Space) : ℝ :=
  Real.smoothTransition (radius p.1 / ε - 1)

theorem axisCutoff_zero {ε : ℝ} (he : 0 < ε) {p : Space} (hp : radius p.1 ≤ ε) :
    axisCutoff ε p = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one he).mpr hp))

theorem axisCutoff_one {ε : ℝ} (he : 0 < ε) {p : Space} (hp : 2*ε ≤ radius p.1) :
    axisCutoff ε p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith [(le_div_iff₀ he).mpr hp]

theorem axisCutoff_smooth {ε : ℝ} (he : 0 < ε) : ContDiff ℝ ∞ (axisCutoff ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hr : 0 < radius p.1
  · have ds : ContDiffAt ℝ ∞ (fun q : Space => ∑ i, q.1 i ^ 2) p := by
      apply ContDiffAt.sum
      intro i _
      exact (((contDiff_apply ℝ ℝ i).comp contDiff_fst).pow 2).contDiffAt
    have dr := ds.sqrt (Real.sqrt_pos.mp hr).ne'
    exact Real.smoothTransition.contDiff.contDiffAt.comp p
      ((dr.div_const ε).sub contDiffAt_const)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have cr : Continuous (fun q : Space => radius q.1) := by unfold radius; fun_prop
    filter_upwards [cr.continuousAt.eventually_lt continuousAt_const ((le_of_not_gt hr).trans_lt he)]
      with q hq
    exact axisCutoff_zero he hq.le

private theorem gradient_cutoff_bound {D ε L : ℝ} (he : 0 < ε) (hd : 0 ≤ D)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, |deriv Real.smoothTransition t| ≤ D)
    (p : Space) (hp : p ∈ cutoffShell ε L) :
    let d := cartesianGradient (axisCutoff ε) p
    pairing d d ≤ (D/ε)^2 := by
  let ψ : P → ℝ := fun y => Real.smoothTransition (y 0 / ε - 1)
  let y : P := ![radius p.1,p.2]
  let t := y 0 / ε - 1
  have dline : HasFDerivAt (fun w : P => w 0 / ε - 1)
      (ε⁻¹ • (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)) y := by
    simpa [div_eq_mul_inv] using (((hasFDerivAt_apply (𝕜 := ℝ) 0 y).mul_const ε⁻¹).sub
      (hasFDerivAt_const (1:ℝ) y))
  have d := (Real.smoothTransition.contDiff.differentiable (by norm_num : (1 : WithTop ℕ∞) ≤ (2:ℕ)) t).hasDerivAt.comp_hasFDerivAt y dline
  have hr := he.trans_le hp.1
  have hsq := lifted_gradient_square ψ p.1 p.2 hr d.differentiableAt
  dsimp only at hsq ⊢
  change pairing (cartesianGradient (scalarLift ψ) (p.1,p.2))
    (cartesianGradient (scalarLift ψ) (p.1,p.2)) ≤ _
  rw [hsq,Fin.sum_univ_two]
  change (fderiv ℝ ψ y (basisVector 0))^2 + (fderiv ℝ ψ y (basisVector 1))^2 ≤ _
  have formula (i : Fin 2) : fderiv ℝ ψ y (basisVector i) =
      deriv Real.smoothTransition t * (basisVector i 0 / ε) := by
    change fderiv ℝ (Real.smoothTransition ∘ (fun w : P => w 0 / ε - 1)) y (basisVector i) = _
    rw [d.fderiv]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have ht : t ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ radius p.1 / ε - 1 ∧ radius p.1 / ε - 1 ≤ 1
    constructor <;> linarith [(one_le_div he).mpr hp.1, (div_le_iff₀ he).mpr hp.2.1]
  have b := div_le_div_of_nonneg_right (bound t ht) he.le
  have e := (sq_le_sq₀ (div_nonneg (abs_nonneg _) he.le) (div_nonneg hd he.le)).mpr b
  simpa [formula,basisVector,div_pow,sq_abs,div_eq_mul_inv,mul_pow,inv_pow] using e

private theorem cutoff_derivative_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0:ℝ) 1, |deriv Real.smoothTransition t| ≤ D := by
  have cont := (Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) cont.continuousOn
  exact ⟨max M 0,le_max_right ..,fun t ht => (hm t ht).trans (le_max_left ..)⟩

/-- The Euclidean gradient of the actual axis cutoff admits one transition
bound, uniform in the height interval and the positive cutoff radius. -/
theorem axis_cutoff_gradient_shell : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε →
    ∀ (L : ℝ) (p : Space), p ∈ cutoffShell ε L →
      pairing (cartesianGradient (axisCutoff ε) p) (cartesianGradient (axisCutoff ε) p) ≤ (B/ε)^2 := by
  obtain ⟨B,hB,bd⟩ := cutoff_derivative_bound
  exact ⟨B,hB,fun he _ => gradient_cutoff_bound he hB bd⟩

/-- The weak-gradient shell error retains the logarithmic size of the phase.
Here L bounds both the height and the outer shell radius. -/
theorem phase_shell_integral {ψ : P → ℝ} {C L ε T V B : ℝ}
    (hC : 0 ≤ C) (he : 0 < ε) (hL : 2*ε ≤ L) (hT : 0 ≤ T) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (φ : Space → ℝ) (v : Space) (b : Space → Space) (hv : pairing v v ≤ V^2)
    (hφ : ∀ p ∈ cutoffShell ε L, |φ p| ≤ T)
    (hb : ∀ p ∈ cutoffShell ε L, pairing (b p) (b p) ≤ (B/ε)^2) :
    |∫ p in cutoffShell ε L, φ p * scalarLift ψ p * pairing v (b p)| ≤
      512*L*T*(|ψ ![L,0]| + C*(1+Real.log (L/ε)))*V*B*ε^3 := by
  let U := |ψ ![L,0]| + C*(1+Real.log (L/ε))
  have hl : 0 < L := by linarith
  have logpos := Real.log_nonneg ((one_le_div he).mpr (by linarith : ε ≤ L))
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have est := shell_integral_bound (fun p => φ p * scalarLift ψ p * pairing v (b p)) he hl.le
    (M := T*U*V*B*ε) (by positivity) (by
      intro p hp
      have hr := he.trans_le hp.1
      have size := phase_log_growth hC hψ grad hr (hp.2.1.trans hL) hp.2.2
      have logle := Real.log_le_log (div_pos hl hr) (div_le_div_of_nonneg_left hl.le he hp.1)
      have phase : |scalarLift ψ p| ≤ U := by
        calc
          _ ≤ |ψ ![radius p.1,p.2] - ψ ![L,0]| + |ψ ![L,0]| := by
            simpa [scalarLift] using abs_add_le (ψ ![radius p.1,p.2] - ψ ![L,0]) (ψ ![L,0])
          _ ≤ _ := by dsimp [U]; linarith [mul_le_mul_of_nonneg_left (add_le_add_left logle 1) hC]
      have dot : |pairing v (b p)| ≤ V*(B/ε) := by
        apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
        rw [sq_abs,mul_pow]
        exact (pairing_sq_le _ _).trans (mul_le_mul hv (hb p hp) (pairing_nonneg _) (sq_nonneg _))
      rw [abs_mul,abs_mul]
      calc
        _ ≤ T*U*(V*(B/ε)) := mul_le_mul (mul_le_mul (hφ p hp) phase (abs_nonneg _) hT)
          dot (abs_nonneg _) (mul_nonneg hT hu)
        _ = _ := by field_simp; ring)
  convert est using 1
  ring

/-- The cutoff error for the weak gradient tends to zero in every fixed
direction. This assertion needs no coefficients and no equilibrium equation. -/
theorem cutoff_phase_tendsto {ψ : P → ℝ} {C L T : ℝ} (hC : 0 ≤ C)
    (hL : 0 < L) (hT : 0 ≤ T) (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0})
    (grad : halfPlaneGradientBound ψ C) (φ : Space → ℝ) (hφ : ∀ p, |φ p| ≤ T) (v : Space) :
    Tendsto (fun ε : ℝ => ∫ p in cutoffShell ε L,
      φ p * scalarLift ψ p * pairing v (cartesianGradient (axisCutoff ε) p))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,bound⟩ := cutoff_derivative_bound
  let V := Real.sqrt (pairing v v)
  have hv : pairing v v ≤ V^2 := (Real.sq_sqrt (pairing_nonneg _)).ge
  have rr : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let M := 512*L*T*V*B
  have upper : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖∫ p in cutoffShell ε L,
      φ p * scalarLift ψ p * pairing v (cartesianGradient (axisCutoff ε) p)‖ ≤
      M*(|ψ ![L,0]| * ε^3+C*L*ε^2) := by
    filter_upwards [self_mem_nhdsWithin, rr.eventually (eventually_lt_nhds (show 0 < L/2 by positivity))]
      with ε he small
    have e : 0 < ε := he
    have est := phase_shell_integral hC e (by linarith : 2*ε ≤ L) hT (Real.sqrt_nonneg _) hB
      hψ grad φ v _ hv (fun p _ => hφ p) (gradient_cutoff_bound e hB bound)
    have lg := Real.log_le_sub_one_of_pos (div_pos hL e)
    have logbound : (1+Real.log (L/ε))*ε ≤ L := (le_div_iff₀ e).mp (by linarith)
    have mpos : 0 ≤ M := by dsimp [M,V]; positivity
    apply est.trans
    have step := mul_le_mul_of_nonneg_left logbound (show 0 ≤ M*C*ε^2 by positivity)
    dsimp only [M] at *
    nlinarith only [step]
  apply squeeze_zero_norm' upper
  simpa using ((tendsto_const_nhds (x := M)).mul
      (((tendsto_const_nhds (x := |ψ ![L,0]|)).mul (rr.pow 3)).add
        ((tendsto_const_nhds (x := C*L)).mul (rr.pow 2))))

/-- For the explicit smooth cutoff the actual constitutive error in the
transition shell tends to zero, with a single derivative bound independent
of ε. The test multiplier need only be bounded there. -/
theorem cutoff_flux_tendsto (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ)
    {H C L T : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ha : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (φ : Space → ℝ) (hφ : ∀ p, |φ p| ≤ T) :
    Tendsto (fun ε : ℝ => ∫ p in cutoffShell ε L,
      φ p * pairing (constitutiveField A ψ p) (cartesianGradient (axisCutoff ε) p))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hd,bound⟩ := cutoff_derivative_bound
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact constitutive_shell_integral A ψ hH hC hL he hT hd ha hψ grad φ _
      (fun p _ => hφ p) (gradient_cutoff_bound he hd bound)
  · have lim : Tendsto (fun ε : ℝ => 512*L*(T*(2*H*C*D))*ε^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 512*L*(T*(2*H*C*D)))).mul
        ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2) : Tendsto _ (𝓝[>] (0:ℝ)) _)
    exact lim

end
end Ericksen.Plane.RadialLift
