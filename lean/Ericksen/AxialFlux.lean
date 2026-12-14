import Ericksen.QuotientDivergence
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Weighted flux density, extended by zero to and below radius zero. -/
def axialFluxDensity (J : P → P) (i : Fin 2) (x : ℝ × ℝ) : ℝ :=
  if 0 < x.1 then x.1 * J ![x.1,x.2] i else 0

/-- The quadratic bound gives a continuous zero trace at the axis for each
weighted component, even if the unweighted current has no prescribed axis values. -/
theorem axialFluxDensity_continuous {J : P → P} {C : ℝ} (hC : 0 ≤ C)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun y => J y i) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0 * J y i| ≤ C*(y 0)^2)
    (i : Fin 2) : Continuous (axialFluxDensity J i) := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy 0 x.1 with hx | hx | hx
  · have nh : {y : P | 0 < y 0} ∈ 𝓝 (e x) := (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds
        (show 0 < (e x) 0 from hx)
    have cont := continuous_fst.continuousAt.mul (((reg i).contDiffAt nh).continuousAt.comp e.continuous.continuousAt)
    apply cont.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hx] with q hq
    simp [axialFluxDensity,hq,e]
  · have zero : axialFluxDensity J i x = 0 := by simp [axialFluxDensity,← hx]
    rw [ContinuousAt,zero,tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _)
    · intro q
      by_cases hq : 0 < q.1
      · simpa [axialFluxDensity,hq] using bound ![q.1,q.2] hq i
      · simpa [axialFluxDensity,hq] using mul_nonneg hC (sq_nonneg q.1)
    · simpa [ContinuousAt,← hx] using (continuous_const.mul (continuous_fst.pow 2)).continuousAt
        (x := x) (f := fun q : ℝ × ℝ => C*q.1^2)
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hx] with q hq
    simp [axialFluxDensity,not_lt_of_gt hq]

/-- Exact balance on the closed rectangle reaching the axis. The top and
bottom faces are retained separately, with their outward signs. -/
theorem axial_flux_rectangle {J : P → P} {k C : ℝ} (hC : 0 ≤ C)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun y => J y i) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0*J y i| ≤ C*(y 0)^2)
    (source : ∀ y : P, 0 < y 0 →
      (∑ i : Fin 2, fderiv ℝ (fun z : P => z 0*J z i) y (basisVector i)) = k*y 0)
    {r : ℝ} (hr : 0 < r) (L : ℝ) :
    k*L*r^2 = ((∫ t in (0 : ℝ)..r, axialFluxDensity J 1 (t,L)) -
      ∫ t in (0 : ℝ)..r, axialFluxDensity J 1 (t,-L)) +
      r*(∫ z in -L..L, J ![r,z] 0) := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let field := fun (i : Fin 2) (y : P) => y 0 * J y i
  -- Only interior derivatives enter Green’s theorem. The chosen extension
  -- gives the polynomial trace k*r on the entire integration rectangle.
  let jet := fun (i : Fin 2) (x : ℝ × ℝ) =>
    if 0 < x.1 then (fderiv ℝ (field i) (e x)).comp e.toContinuousLinearMap
    else (if i = 0 then k*x.1 else 0) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have derivative (i : Fin 2) (x : ℝ × ℝ) (hx : 0 < x.1) :
      HasFDerivAt (axialFluxDensity J i) (jet i x) x := by
    have nh : {y : P | 0 < y 0} ∈ 𝓝 (e x) := (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds
      (show 0 < (e x) 0 from hx)
    have df : DifferentiableAt ℝ (field i) (e x) :=
      (differentiableAt_apply 0 (e x)).mul (((reg i).contDiffAt nh).differentiableAt le_rfl)
    rw [show jet i x = _ from if_pos hx]
    apply (df.hasFDerivAt.comp x e.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hx] with q hq
    simp [axialFluxDensity,hq,field,e,Function.comp_def]
  have div (x : ℝ × ℝ) : jet 0 x (1,0) + jet 1 x (0,1) = k*x.1 := by
    by_cases hx : 0 < x.1
    · simp only [jet,if_pos hx,ContinuousLinearMap.comp_apply]
      have e0 : e (1,0) = basisVector 0 := by ext i; fin_cases i <;> rfl
      have e1 : e (0,1) = basisVector 1 := by ext i; fin_cases i <;> rfl
      simpa only [Fin.sum_univ_two,← e0,← e1] using source (e x) hx
    · simp [jet,hx]
  have smooth := axialFluxDensity_continuous hC reg bound
  have inner {i : Fin 2} (x : ℝ × ℝ)
      (hx : x ∈ Ioo (min 0 r) (max 0 r) ×ˢ Ioo (min (-L) L) (max (-L) L) \ ∅) :=
    derivative i x (by simpa [min_eq_left hr.le] using hx.1.1.1)
  have balance := integral2_divergence_prod_of_hasFDerivWithinAt_off_countable
    (axialFluxDensity J 0) (axialFluxDensity J 1) (jet 0) (jet 1) 0 (-L) r L ∅ countable_empty
    (smooth 0).continuousOn (smooth 1).continuousOn (@inner 0) (@inner 1) (by
      simp only [div]
      exact (continuous_const.mul continuous_fst).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  simp only [div, intervalIntegral.integral_const, smul_eq_mul] at balance
  have bulk : (∫ x in (0 : ℝ)..r, (L - -L) * (k*x)) = k*L*r^2 := by
    calc
      _ = ((L - -L)*k)*(∫ x in (0 : ℝ)..r, x) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by rw [integral_id]; ring
  rw [bulk] at balance
  simpa [axialFluxDensity,hr,intervalIntegral.integral_const_mul] using balance

/-- One end cap contributes at most C r³/3 at every height. -/
theorem axial_flux_cap_bound {J : P → P} {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0*J y i| ≤ C*(y 0)^2)
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |∫ t in (0 : ℝ)..r, axialFluxDensity J 1 (t,z)| ≤ C*r^3/3 := by
  have major (t : ℝ) : ‖axialFluxDensity J 1 (t,z)‖ ≤ C*t^2 := by
    by_cases ht : 0 < t
    · simpa [axialFluxDensity,ht,Real.norm_eq_abs,abs_mul] using bound ![t,z] ht 1
    · simpa [axialFluxDensity,ht] using mul_nonneg hC (sq_nonneg t)
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (a := (0 : ℝ)) (b := r) (μ := volume) (Eventually.of_forall major)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_pow] at h
  norm_num at h
  rw [abs_of_nonneg (show 0 ≤ C * (r^3/3) by positivity)] at h
  linarith

/-- Finite-length radial flux on a nonperiodic axial segment (§H.6.5). -/
theorem finite_axial_flux {J : P → P} {k C : ℝ} (hC : 0 ≤ C)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun y => J y i) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0*J y i| ≤ C*(y 0)^2)
    (source : ∀ y : P, 0 < y 0 →
      (∑ i : Fin 2, fderiv ℝ (fun z : P => z 0*J z i) y (basisVector i)) = k*y 0)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    |(∫ z in -L..L, J ![r,z] 0/r)/(2*L)-k/2| ≤ C*r/(3*L) := by
  let cap := fun z : ℝ => ∫ t in (0 : ℝ)..r, axialFluxDensity J 1 (t,z)
  let side := ∫ z in -L..L, J ![r,z] 0
  have balance : k*L*r^2 = (cap L-cap (-L)) + r*side :=
    axial_flux_rectangle hC reg bound source hr L
  have capBound (z : ℝ) : |cap z| ≤ C*r^3/3 := axial_flux_cap_bound hC bound hr z
  have scale : 0 < 2*L*r^2 := by positivity
  rw [intervalIntegral.integral_div]
  change |side/r/(2*L)-k/2| ≤ _
  have error : side/r/(2*L)-k/2 = (cap (-L)-cap L)/(2*L*r^2) := by
    calc
      _ = (r*side-k*L*r^2)/(2*L*r^2) := by field_simp; ring
      _ = _ := by congr 1; linarith only [balance]
  rw [error,abs_div,abs_of_pos scale,div_le_iff₀ scale]
  calc
    |cap (-L)-cap L| ≤ |cap (-L)|+|cap L| := abs_sub _ _
    _ ≤ C*r^3/3+C*r^3/3 := add_le_add (capBound _) (capBound _)
    _ = _ := by field_simp; ring

/-- At each fixed positive radius the long axial mean converges to k/2. -/
theorem axial_flux_mean_tendsto {J : P → P} {k C : ℝ} (hC : 0 ≤ C)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun y => J y i) {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i, |y 0*J y i| ≤ C*(y 0)^2)
    (source : ∀ y : P, 0 < y 0 →
      (∑ i : Fin 2, fderiv ℝ (fun z : P => z 0*J z i) y (basisVector i)) = k*y 0)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℝ => (∫ z in -L..L, J ![r,z] 0/r)/(2*L)) atTop (𝓝 (k/2)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero' (g := fun L : ℝ => C*r/(3*L)) (Eventually.of_forall fun L => abs_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact finite_axial_flux hC reg bound source hr hL
  · have lim := (tendsto_const_nhds (x := C*r/3)).mul tendsto_inv_atTop_zero
    rw [mul_zero] at lim
    apply lim.congr
    intro L
    simp [div_eq_mul_inv,mul_inv_rev]
    ring

end
end Ericksen.Plane.RadialLift
