import Ericksen.SmoothMeridianApproximation
import Ericksen.MeasurableQuotientLiouville

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- Distributional equilibrium on the open half-plane, using smooth compact tests
which vanish up to some strictly positive radius. -/
def distributionalMeridianBalance (A : P→Fin 2→Fin 2→ℝ) (ψ : P→ℝ) : Prop :=
  ∀ t : P→ℝ,ContDiff ℝ ∞ t → HasCompactSupport t →
    (∃ ε : ℝ,0<ε ∧ ∀ y : P,y 0≤ε → t y=0) → ∫ y,meridianWork A ψ t y=0

/-- Each weighted quotient flux component is bounded by 2HC r² at positive radius. -/
theorem cubic_flux_bound {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ} (hH : 0≤H) (hC : 0≤C)
    (bd : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H) (grad : halfPlaneGradientBound ψ C)
    {y : P} (hy : 0<y 0) (i : Fin 2) : |y 0^3*quotientFlux A ψ i y| ≤ 2*H*C*(y 0)^2 := by
  have g := grad y hy
  rw [Fin.sum_univ_two] at g
  have entryDeriv (j : Fin 2) : |fderiv ℝ ψ y (basisVector j)|≤C/y 0 := by
    apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg hC hy.le)).mp
    rw [sq_abs]
    fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (fderiv ℝ ψ y (basisVector 0)),sq_nonneg (fderiv ℝ ψ y (basisVector 1))]
  have term (j : Fin 2) := mul_le_mul (bd y hy i j) (entryDeriv j) (abs_nonneg _) hH
  have q : |quotientFlux A ψ i y| ≤ H*(C/y 0)+H*(C/y 0) := by
    unfold quotientFlux
    rw [Fin.sum_univ_two]
    exact (abs_add_le ..).trans (by simpa only [abs_mul] using add_le_add (term 0) (term 1))
  rw [abs_mul,abs_of_nonneg (pow_nonneg hy.le 3)]
  apply (mul_le_mul_of_nonneg_left q (pow_nonneg hy.le 3)).trans_eq
  field_simp
  ring

/-- Smooth distributional tests imply the compact C¹ quotient test law. The
approximation has a common positive-radius cutoff and an integrable majorant. -/
theorem quotient_balance_of_distributional {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : ∀ i j,Measurable (fun y=>A y i j)) (hH : 0≤H) (hC : 0≤C)
    (bd : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H) (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0})
    (grad : halfPlaneGradientBound ψ C) (dist : distributionalMeridianBalance A ψ) : quotientMeridianBalance A ψ := by
  intro t ct hc cut
  obtain ⟨ε,ep,zero⟩ := cut
  obtain ⟨s,K,D,kc,dn,hs,lim⟩ := smooth_meridian_tests ct hc ep zero
  obtain ⟨R,rad⟩ := kc.exists_bound_of_continuousOn (continuous_apply (0:Fin 2)).continuousOn
  let U := 2*H*C*R^2
  let L := ∑ i : Fin 2,U*(D*‖(basisVector i : P)‖)
  have int (n : ℕ) := meridianWork_integrable meas hH bd reg ((hs n).1.of_le (by simp))
    (kc.of_isClosed_subset isClosed_closure (hs n).2.1) (half_pos ep) (hs n).2.2.1
  have major (n : ℕ) (y : P) : ‖meridianWork A ψ (s n) y‖≤K.indicator (fun _=>L) y := by
    by_cases mem : y∈K
    · rw [indicator_of_mem mem]
      by_cases pos : 0<y 0
      · have rr : (y 0)^2≤R^2 := by
          have le := rad y mem
          rw [Real.norm_eq_abs,abs_of_pos pos] at le
          exact pow_le_pow_left₀ pos.le le 2
        unfold meridianWork
        rw [Finset.mul_sum]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc,Real.norm_eq_abs,abs_mul]
        have d := (fderiv ℝ (s n) y).le_opNorm (basisVector i)
        exact mul_le_mul ((cubic_flux_bound hH hC bd grad pos i).trans
          (mul_le_mul_of_nonneg_left rr (by positivity)))
          (d.trans (mul_le_mul_of_nonneg_right ((hs n).2.2.2 y) (norm_nonneg _)))
          (abs_nonneg _) (by dsimp [U];positivity)
      · have dz := cut_fderiv_zero (hs n).2.2.1 ((not_lt.mp pos).trans_lt (half_pos ep))
        simp only [meridianWork,dz,ContinuousLinearMap.zero_apply,mul_zero,Finset.sum_const_zero,norm_zero]
        dsimp [L,U]
        positivity
    · have outside : y∉tsupport (fderiv ℝ (s n)) := fun h=>mem ((hs n).2.1 (tsupport_fderiv_subset ℝ h))
      simp [indicator_of_not_mem mem,meridianWork,image_eq_zero_of_nmem_tsupport outside]
  have conv := tendsto_integral_of_dominated_convergence (K.indicator (fun _=>L))
    (fun n=>(int n).aestronglyMeasurable)
    ((integrableOn_const.mpr (.inr kc.measure_lt_top)).integrable_indicator kc.measurableSet)
    (fun n=>Eventually.of_forall (major n)) (f:=meridianWork A ψ t) (Eventually.of_forall fun y=>by
      unfold meridianWork
      apply Tendsto.const_mul
      apply tendsto_finset_sum
      intro i _
      apply Tendsto.const_mul
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).continuous.continuousAt.tendsto.comp (lim y))
  have z (n : ℕ) := dist (s n) (hs n).1 (kc.of_isClosed_subset isClosed_closure (hs n).2.1)
    ⟨ε/2,half_pos ep,(hs n).2.2.1⟩
  simpa only [z] using tendsto_nhds_unique conv (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(z n).symm))

/-- The full half-plane Liouville lemma with distributional equilibrium and
essentially bounded measurable symmetric coefficients. All interior estimates
are derived for the same solution. -/
theorem distributional_quotient_liouville {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {lo H C : ℝ}
    (hl : 0<lo) (hH : 0≤H) (hC : 0≤C)
    (meas : ∀ i j,AEMeasurable (fun y=>A y i j) (volume.restrict {y : P | 0<y 0}))
    (bounds : ∀ᵐ y ∂volume.restrict {y : P | 0<y 0},
      (∀ i j,A y i j=A y j i ∧ |A y i j|≤H) ∧
      ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    (weak : distributionalMeridianBalance A ψ) : ∃ c : ℝ,EqOn ψ (fun _=>c) {y | 0<y 0} := by
  obtain ⟨B,mb,eq,bb⟩ := elliptic_meridian_representative hl hH meas bounds
  have wb : distributionalMeridianBalance B ψ := by
    intro t ct hc cut
    apply Eq.trans _ (weak t ct hc cut)
    apply integral_congr_ae
    filter_upwards [eq] with y hy
    by_cases pos : 0<y 0
    · simp only [meridianWork,quotientFlux,hy pos]
    · obtain ⟨ε,ep,z⟩:=cut
      simp [meridianWork,cut_fderiv_zero z ((not_lt.mp pos).trans_lt ep)]
  have bd := fun y hy i j=>((bb y hy).1 i j).2
  have law := quotient_balance_of_distributional mb (le_max_of_le_right hH) hC bd reg grad wb
  exact weak_quotient_liouville ⟨le_max_of_le_right hH,hC,mb,bd,reg,grad,law⟩ hl
    (fun y hy i j=>((bb y hy).1 i j).1) (fun y hy=>(bb y hy).2)

end
end Ericksen.Variable

