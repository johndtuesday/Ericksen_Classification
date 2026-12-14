import Ericksen.AxisLimit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private theorem radius_cont : Continuous (fun p : Space => radius p.1) := by unfold radius; fun_prop

private theorem radius_smooth {p : Space} (h : 0 < radius p.1) : ContDiffAt ℝ ∞ (fun q : Space => radius q.1) p := by
  have ds : ContDiffAt ℝ ∞ (fun q : Space => ∑ i, q.1 i ^ 2) p := by
    apply ContDiffAt.sum
    intro i _
    exact (((contDiff_apply ℝ ℝ i).comp contDiff_fst).pow 2).contDiffAt
  exact ds.sqrt (Real.sqrt_pos.mp h).ne'

private theorem coords_smooth {p : Space} (h : 0 < radius p.1) :
    ContDiffAt ℝ ∞ (fun q : Space => (![radius q.1,q.2] : P)) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact radius_smooth h
  · exact contDiff_snd.contDiffAt

theorem scalarLift_contDiffAt_regular {ψ : P → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) {p : Space}
    (h : 0 < radius p.1) : ContDiffAt ℝ 1 (scalarLift ψ) p := by
  have op : IsOpen {q : P | 0 < q 0} := isOpen_lt continuous_const (continuous_apply _)
  have nh : {q : P | 0 < q 0} ∈ 𝓝 (![radius p.1,p.2] : P) := op.mem_nhds
    (show 0 < (![radius p.1,p.2] : P) 0 from h)
  exact ((hψ.contDiffAt nh).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp p
    ((coords_smooth h).of_le (by simp))

private theorem flux_smooth {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) {p : Space} (hr : 0 < radius p.1) :
    ContDiffAt ℝ 1 (constitutiveField A ψ) p := by
  let y : P := ![radius p.1,p.2]
  let F := quotientFlux A ψ
  have op : IsOpen {q : P | 0 < q 0} := isOpen_lt continuous_const (continuous_apply _)
  have nh : {q : P | 0 < q 0} ∈ 𝓝 y := op.mem_nhds hr
  have comp (i : Fin 2) : ContDiffAt ℝ 1 (F i) y := by
    apply ContDiffAt.sum
    intro j _
    exact ((ha i j).contDiffAt nh).mul (((hψ.contDiffAt nh).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const)
  have lifted (i : Fin 2) := (comp i).comp p ((coords_smooth hr).of_le (by simp))
  have regular : ContDiffAt ℝ 1 (flux (F 0) (F 1)) p := by
    apply ContDiffAt.prodMk _ (lifted 1)
    apply contDiffAt_pi.mpr
    intro i
    exact (lifted 0).mul ((((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt).div
      ((radius_smooth hr).of_le (by simp)) hr.ne')
  apply regular.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt radius_cont.continuousAt hr] with q hq
  exact constitutive_flux A ψ q.1 q.2 hq ((hψ.contDiffAt (op.mem_nhds hq)).differentiableAt (by norm_num))

/-- Green's formula with a compact smooth test supported a positive distance
from the axis. The scalar field need only be C¹ on the complement of the axis. -/
private theorem regular_green {f φ : Space → ℝ}
    (hf : ∀ p : Space, 0 < radius p.1 → ContDiffAt ℝ 1 f p)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {s : ℝ} (hs : 0 < s)
    (hz : ∀ p : Space, radius p.1 ≤ s → φ p = 0) (v : Space) :
    Integrable (fun p => φ p * fderiv ℝ f p v) ∧
    Integrable (fun p => f p * fderiv ℝ φ p v) ∧
    (∫ p, f p * fderiv ℝ φ p v) = -(∫ p, φ p * fderiv ℝ f p v) := by
  let g := fun p => axisCutoff (s/4) p * f p
  have he : 0 < s/4 := by positivity
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : 0 < radius p.1
    · exact ((axisCutoff_smooth he).contDiffAt.of_le (by simp)).mul (hf p hp)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [radius_cont.continuousAt.eventually_lt continuousAt_const ((le_of_not_gt hp).trans_lt he)] with q hq
      simp [g,axisCutoff_zero he hq.le]
  have dg : Continuous (fun p => fderiv ℝ g p v) :=
    (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  have dt : Continuous (fun p => fderiv ℝ φ p v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ct : HasCompactSupport (fun p => fderiv ℝ φ p v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
  have left := (hg.continuous.mul dt).integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.mul_left ct)
  have right := (dg.mul hφ.continuous).integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.mul_left hc)
  have bulk := (hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.mul_left hc)
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have parts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable right left bulk
    (hg.differentiable le_rfl) (hφ.differentiable (by simp))
  have same (p : Space) : g p * fderiv ℝ φ p v = f p * fderiv ℝ φ p v ∧
      fderiv ℝ g p v * φ p = φ p * fderiv ℝ f p v := by
    by_cases big : s/2 < radius p.1
    · have ev : g =ᶠ[𝓝 p] f := by
        filter_upwards [continuousAt_const.eventually_lt radius_cont.continuousAt big] with q hq
        simp [g,axisCutoff_one he (by linarith : 2*(s/4) ≤ radius q.1)]
      rw [ev.eq_of_nhds,ev.fderiv_eq,mul_comm (fderiv ℝ f p v)]
      exact ⟨rfl,rfl⟩
    · have ev : φ =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
        filter_upwards [radius_cont.continuousAt.eventually_lt continuousAt_const
          (show radius p.1 < s by linarith [le_of_not_gt big])] with q hq
        exact hz q hq.le
      simp [ev.eq_of_nhds,ev.fderiv_eq]
  have l := funext fun p => (same p).1
  have r := funext fun p => (same p).2
  rw [l] at left
  rw [r] at right
  rw [l,r] at parts
  exact ⟨right,left,parts⟩

/-- The off-axis classical gradient gives integration by parts for tests that
vanish on a tube. This step uses local C² regularity, with no growth bound. -/
theorem punctured_gradient_test {ψ : P → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (hz : ∀ p : Space, radius p.1 ≤ s → φ p = 0) (v : Space) :
    (∫ p, scalarLift ψ p * pairing v (cartesianGradient φ p)) =
    -(∫ p, φ p * pairing v (cartesianGradient (scalarLift ψ) p)) := by
  have ibp := (regular_green (fun _ hp => scalarLift_contDiffAt_regular hψ hp) (hφ.of_le (by simp)) hc hs hz v).2.2
  rw [show (fun p => scalarLift ψ p * pairing v (cartesianGradient φ p)) =
    (fun p => scalarLift ψ p * fderiv ℝ φ p v) from funext fun p => by
      rw [pairing_gradient_eq_fderiv ((hφ.differentiable (by simp)).differentiableAt)]]
  rw [ibp]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_positive_radius] with p hp
  rw [pairing_gradient_eq_fderiv ((scalarLift_contDiffAt_regular hψ hp).differentiableAt le_rfl)]

private theorem horizontal_partial {f : Space → ℝ} {p : Space} (hf : DifferentiableAt ℝ f p)
    (i : Fin 4) : fderiv ℝ f p (basisVector i,0) = (cartesianGradient f p).1 i := by
  rw [←pairing_gradient_eq_fderiv hf]
  simp [pairing,basisVector]

private theorem vertical_partial {f : Space → ℝ} {p : Space} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0,1) = (cartesianGradient f p).2 := by
  rw [←pairing_gradient_eq_fderiv hf]
  simp [pairing]

/-- The weighted two-coordinate equilibrium equation implies the
five-coordinate flux identity for every C¹ test vanishing on a tube. -/
theorem punctured_flux_test_c1 {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (eqn : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
      (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (hz : ∀ p : Space, radius p.1 ≤ s → φ p = 0) :
    Integrable (fun p => pairing (constitutiveField A ψ p) (cartesianGradient φ p)) ∧
    (∫ p, pairing (constitutiveField A ψ p) (cartesianGradient φ p)) = 0 := by
  let F := constitutiveField A ψ
  let Xf := fun (i : Fin 4) (p : Space) => (F p).1 i
  let Zf := fun p : Space => (F p).2
  let e := fun i : Fin 4 => ((basisVector i,0) : Space)
  let z : Space := (0,1)
  have hx (i : Fin 4) (p : Space) (hp : 0 < radius p.1) : ContDiffAt ℝ 1 (Xf i) p :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp p ((flux_smooth ha hψ hp).fst)
  have hv (p : Space) (hp : 0 < radius p.1) : ContDiffAt ℝ 1 Zf p := (flux_smooth ha hψ hp).snd
  have xi (i : Fin 4) := regular_green (hx i) hφ hc hs hz (e i)
  have zi := regular_green hv hφ hc hs hz z
  have bulk (p : Space) : pairing (F p) (cartesianGradient φ p) =
      (∑ i, Xf i p * fderiv ℝ φ p (e i)) + Zf p * fderiv ℝ φ p z := by
    have d := (hφ.differentiable (by simp)).differentiableAt (x := p)
    simp only [e,z,horizontal_partial d,vertical_partial d,pairing,Xf,Zf]
  have zero : ∀ᵐ p : Space, (∑ i, φ p * fderiv ℝ (Xf i) p (e i)) +
      φ p * fderiv ℝ Zf p z = 0 := by
    filter_upwards [ae_positive_radius] with p hp
    have h := off_axis_equilibrium A ψ ha hψ p.1 p.2 hp (eqn _ hp)
    rw [←Finset.mul_sum, ←mul_add]
    apply mul_eq_zero_of_right
    simpa only [e,z,horizontal_partial ((hx _ p hp).differentiableAt le_rfl),
      vertical_partial ((hv p hp).differentiableAt le_rfl),cartesianGradient,Xf,Zf,F,cartesianDiv] using h
  have integ := integral_congr_ae (μ := volume) zero
  rw [integral_add (integrable_finset_sum _ (fun i _ => (xi i).1)) zi.1,
    integral_finset_sum _ (fun i _ => (xi i).1)] at integ
  simp only [integral_zero] at integ
  constructor
  · simp_rw [show constitutiveField A ψ = F from rfl,bulk]
    exact (integrable_finset_sum _ (fun i _ => (xi i).2.1)).add zi.2.1
  change (∫ p, pairing (F p) (cartesianGradient φ p)) = 0
  simp_rw [bulk]
  rw [integral_add (integrable_finset_sum _ (fun i _ => (xi i).2.1)) zi.2.1,
    integral_finset_sum _ (fun i _ => (xi i).2.1)]
  simp_rw [fun i => (xi i).2.2, zi.2.2]
  rw [Finset.sum_neg_distrib]
  linarith

/-- The weighted two-coordinate equilibrium equation implies the
five-coordinate flux identity for every smooth test vanishing on a tube. -/
theorem punctured_flux_test {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (eqn : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
      (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (hz : ∀ p : Space, radius p.1 ≤ s → φ p = 0) :
    (∫ p, pairing (constitutiveField A ψ p) (cartesianGradient φ p)) = 0 :=
  (punctured_flux_test_c1 ha hψ eqn (hφ.of_le (by simp)) hc hs hz).2

end
end Ericksen.Plane.RadialLift
