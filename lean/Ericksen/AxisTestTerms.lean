import Ericksen.AxisCutoff

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private def components (l : Space →L[ℝ] ℝ) : Space :=
  (fun i => l (basisVector i,0), l (0,1))

private theorem continuous_components : Continuous components := by
  exact (continuous_pi fun _ => continuous_id.clm_apply continuous_const).prodMk
    (continuous_id.clm_apply continuous_const)

private theorem gradient_components {f : Space → ℝ} {p : Space} (h : DifferentiableAt ℝ f p) :
    cartesianGradient f p = components (fderiv ℝ f p) := by
  rcases p with ⟨x,z⟩
  let p : Space := (x,z)
  have line (v : Space) : deriv (fun t : ℝ => f (p + t • v)) 0 = fderiv ℝ f p v := by
    have d : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have hf : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using h.hasFDerivAt
    simpa using (hf.comp_hasDerivAt 0 d).deriv
  dsimp only [p] at line
  apply Prod.ext
  · funext i
    simpa [cartesianGradient,components,Prod.smul_mk,Prod.mk_add_mk] using
      line (basisVector i,0)
  · simpa [cartesianGradient,components,Prod.smul_mk,Prod.mk_add_mk] using line (0,1)

/-- In the stated Cartesian product coordinates the five-term pairing with
the coordinate gradient evaluates the Fréchet derivative in any direction. -/
theorem pairing_gradient_eq_fderiv {f : Space → ℝ} {p : Space} (h : DifferentiableAt ℝ f p)
    (v : Space) : pairing v (cartesianGradient f p) = fderiv ℝ f p v := by
  have decomp : (∑ i : Fin 4, v.1 i • ((basisVector i,0) : Space)) + v.2 • ((0,1) : Space) = v := by
    ext j <;> simp [Finset.sum_apply,basisVector,Prod.fst_sum,Prod.snd_sum]
  conv_rhs => rw [← decomp]
  simp only [map_add,map_sum,map_smul,gradient_components h,pairing,components,smul_eq_mul]

theorem compact_test_gradient {φ : Space → ℝ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (cartesianGradient φ) ∧ HasCompactSupport (cartesianGradient φ) := by
  have eq : cartesianGradient φ = components ∘ fderiv ℝ φ :=
    funext fun p => gradient_components ((h.differentiable (by simp)).differentiableAt)
  rw [eq]
  exact ⟨continuous_components.comp (h.continuous_fderiv (by simp)),
    (hc.fderiv ℝ).comp_left (g := components) (by ext <;> simp [components])⟩

private theorem compact_pairing_integrable {F G : Space → Space}
    (mF : AEStronglyMeasurable F volume)
    (energy : ∀ K : Set Space, IsCompact K → IntegrableOn (fun p => pairing (F p) (F p)) K)
    (hG : Continuous G) (hs : HasCompactSupport G) :
    Integrable (fun p => pairing (F p) (G p)) := by
  let K := tsupport G
  have hK : IsCompact K := hs
  have cp : Continuous (fun p : Space × Space => pairing p.1 p.2) := by unfold pairing; fun_prop
  have cg : Continuous (fun p => pairing (G p) (G p)) := cp.comp (hG.prodMk hG)
  obtain ⟨M,hm⟩ := hK.exists_bound_of_continuousOn cg.continuousOn
  have m := cp.comp_aestronglyMeasurable (mF.prodMk hG.aestronglyMeasurable)
  have ig : IntegrableOn (fun p => pairing (F p) (G p)) K := by
    have base : IntegrableOn (fun _ : Space => (1:ℝ)) K := integrableOn_const.mpr (.inr hK.measure_lt_top)
    apply (base.add ((energy K hK).const_mul M)).mono' m.restrict
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    have b := (le_abs_self (pairing (G p) (G p))).trans (hm p hp)
    have hsq := (pairing_sq_le (F p) (G p)).trans
      (mul_le_mul_of_nonneg_left b (pairing_nonneg _))
    change ‖pairing (F p) (G p)‖ ≤ 1 + M * pairing (F p) (F p)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (pairing (F p) (G p)),sq_nonneg (|pairing (F p) (G p)|-1)]
  have ind : K.indicator (fun p => pairing (F p) (G p)) = fun p => pairing (F p) (G p) := by
    apply indicator_eq_self.mpr
    apply Function.support_subset_iff'.mpr
    intro p hp
    simp [image_eq_zero_of_nmem_tsupport hp,pairing]
  simpa only [ind] using ig.integrable_indicator hK.measurableSet

/-- All three global integrability assertions in the weak-axis test formulation.
The compactly supported test is smooth and the coefficient matrix is bounded
and continuous at positive radius. No divergence equation is used. -/
theorem weak_test_integrability {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ v : Space, Integrable (fun p => scalarLift ψ p * pairing v (cartesianGradient φ p)) ∧
      Integrable (fun p => φ p * pairing v (cartesianGradient (scalarLift ψ) p))) ∧
    Integrable (fun p => pairing (constitutiveField A ψ p) (cartesianGradient φ p)) := by
  have ⟨cg,cs⟩ := compact_test_gradient hφ hc
  have mD := gradient_aestronglyMeasurable hψ
  have mJ := flux_aestronglyMeasurable hψ ha
  have cp (v : Space) : Continuous (pairing v) := by unfold pairing; fun_prop
  constructor
  · intro v
    constructor
    · have locally : LocallyIntegrable (scalarLift ψ) := by
        apply locallyIntegrable_iff.mpr
        intro K hK
        have one : IntegrableOn (fun _ : Space => (1:ℝ)) K := integrableOn_const.mpr (.inr hK.measure_lt_top)
        apply (one.add (local_phase_and_gradient_energy hC hψ grad hK).1).mono'
          (scalar_aestronglyMeasurable hψ.continuousOn).restrict
        filter_upwards with p
        change ‖scalarLift ψ p‖ ≤ 1 + scalarLift ψ p ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [sq_abs (scalarLift ψ p),sq_nonneg (|scalarLift ψ p|-1)]
      have res := locally.integrable_smul_left_of_hasCompactSupport ((cp v).comp cg)
        (cs.comp_left (g := pairing v) (by simp [pairing]))
      simpa [smul_eq_mul,mul_comm] using res
    · have localD : LocallyIntegrable (fun p => pairing v (cartesianGradient (scalarLift ψ) p)) := by
        apply locallyIntegrable_iff.mpr
        intro K hK
        have one : IntegrableOn (fun _ : Space => (1:ℝ)) K := integrableOn_const.mpr (.inr hK.measure_lt_top)
        apply (one.add ((local_phase_and_gradient_energy hC hψ grad hK).2.const_mul (pairing v v))).mono'
          ((cp v).comp_aestronglyMeasurable mD).restrict
        filter_upwards with p
        let D := cartesianGradient (scalarLift ψ) p
        change |pairing v D| ≤ 1 + pairing v v * pairing D D
        nlinarith [pairing_sq_le v D, sq_abs (pairing v D),sq_nonneg (|pairing v D|-1)]
      exact localD.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  · exact compact_pairing_integrable mJ (fun _ hK => local_flux_energy hH ha bound hψ grad hK) cg cs

end
end Ericksen.Plane.RadialLift
