import Ericksen.AxisCutoffEnergy
import Ericksen.LowerLevelEnergy

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Both cutoffs are kept explicit. The phase need only be C² off the axis. -/
def levelTest (ψ : P → ℝ) (k : ℝ) (η : Space → ℝ) (n : ℕ) (ε : ℝ) (p : Space) :=
  axisCutoff ε p * (η p * levelProfile n (scalarLift ψ p-k))

theorem levelTest_regular {ψ : P → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    {η : Space → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (k : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ 1 (levelTest ψ k η n ε) ∧ HasCompactSupport (levelTest ψ k η n ε) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,
    (hc.mul_right (f' := fun p => levelProfile n (scalarLift ψ p-k))).mul_left⟩
  by_cases hp : 0 < radius p.1
  · exact ((axisCutoff_smooth he).of_le (by simp)).contDiffAt.mul
      ((hη.of_le (by simp)).contDiffAt.mul ((strict_level_profile n).1.contDiffAt.comp p
        ((scalarLift_contDiffAt_regular hψ hp).sub contDiffAt_const)))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have cr : Continuous (fun q : Space => radius q.1) := by unfold radius; fun_prop
    filter_upwards [cr.continuousAt.eventually_lt continuousAt_const ((le_of_not_gt hp).trans_lt he)] with q hq
    simp [levelTest,axisCutoff_zero he hq.le]

private theorem triple_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b c : ℝ) (l m n : V) :
    ‖a • l + b • m + c • n‖^2 ≤ 3*(a^2*‖l‖^2+b^2*‖m‖^2+c^2*‖n‖^2) := by
  have first := (norm_add_le (a • l+b • m) (c • n)).trans
    (add_le_add_right (norm_add_le (a • l) (b • m)) _)
  simp only [norm_smul,Real.norm_eq_abs] at first
  have bd := pow_le_pow_left₀ (norm_nonneg _) first 2
  have calc3 (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  simpa only [mul_pow,sq_abs] using bd.trans (calc3 _ _ _)

/-- Pointwise derivative estimate for the regularized test. The phase-gradient
term is supported on the strict superlevel set, even when that level has
positive measure. All squared gradients except the cutoff error use the
Euclidean Cartesian pairing. -/
theorem levelTest_derivative_energy {ψ : P → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    {η : Space → ℝ} (hη : ContDiff ℝ ∞ η) (k : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε)
    (p : Space) (hp : 0 < radius p.1) :
    let u := scalarLift ψ
    let D := cartesianGradient u p
    let G := cartesianGradient η p
    ‖fderiv ℝ (levelTest ψ k η n ε) p‖^2 ≤ 3*
      (((n:ℝ)+1)^2*(η p^2*‖fderiv ℝ (axisCutoff ε) p‖^2) +
       5*((max (u p-k) 0)^2*pairing G G + (if k < u p then η p^2 * pairing D D else 0))) := by
  intro u D G
  let χ := axisCutoff ε
  let t := u p-k
  let F := levelProfile n
  let a := η p*F t
  let b := χ p*F t
  let c := χ p*η p*deriv F t
  have dχ := ((axisCutoff_smooth he).differentiable (by simp)).differentiableAt (x := p)
  have dη := (hη.differentiable (by simp)).differentiableAt (x := p)
  have du := (scalarLift_contDiffAt_regular hψ hp).differentiableAt le_rfl
  have du' : HasFDerivAt (fun q => u q-k) (fderiv ℝ u p) p := du.hasFDerivAt.sub_const k
  have dF := (((strict_level_profile n).1.differentiable le_rfl t).hasDerivAt).comp_hasFDerivAt p du'
  have dv := dχ.hasFDerivAt.mul (dη.hasFDerivAt.mul dF)
  have formula : fderiv ℝ (levelTest ψ k η n ε) p =
      a • fderiv ℝ χ p + b • fderiv ℝ η p + c • fderiv ℝ u p := by
    rw [show fderiv ℝ (levelTest ψ k η n ε) p = _ from dv.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [a,b,c,F,t,χ,smul_eq_mul,Function.comp_apply]
    ring
  have hχ : (χ p)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one (radius p.1 / ε - 1)) 2
  have lim := (strict_level_profile n).2.1 t
  have fb : (F t)^2 ≤ ((n:ℝ)+1)^2 := by simpa [sq_abs,F] using pow_le_pow_left₀ (abs_nonneg _) lim.1 2
  have fw : (F t)^2 ≤ (max (u p-k) 0)^2 := by simpa [sq_abs,t,F] using pow_le_pow_left₀ (abs_nonneg _) lim.2.1 2
  have db : (deriv F t)^2 ≤ 1 := by simpa [sq_abs,F] using pow_le_pow_left₀ (abs_nonneg _) lim.2.2.1 2
  have h1 : a^2*‖fderiv ℝ χ p‖^2 ≤ ((n:ℝ)+1)^2*(η p^2*‖fderiv ℝ χ p‖^2) := by
    calc
      _ = (F t)^2*(η p^2*‖fderiv ℝ χ p‖^2) := by dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right fb (by positivity)
  have h2 : b^2*‖fderiv ℝ η p‖^2 ≤ 5*((max (u p-k) 0)^2*pairing G G) := by
    have be : b^2 ≤ (max (u p-k) 0)^2 := by
      rw [show b^2 = (χ p)^2*(F t)^2 by dsimp [b]; ring]
      exact (mul_le_of_le_one_left (sq_nonneg _) hχ).trans fw
    exact (mul_le_mul be (fderiv_norm_sq_le_cartesian dη) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h3 : c^2*‖fderiv ℝ u p‖^2 ≤ 5*(if k < u p then η p^2*pairing D D else 0) := by
    by_cases act : k < u p
    · rw [if_pos act]
      have ce : c^2 ≤ η p^2 := by
        dsimp only [c]; simp only [mul_pow]
        exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) db).trans
          (mul_le_of_le_one_left (sq_nonneg _) hχ)
      exact (mul_le_mul ce (fderiv_norm_sq_le_cartesian du) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    · have zero := lim.2.2.2 (sub_nonpos.mpr (le_of_not_gt act))
      simp [c,F,zero,act]
  rw [formula]
  exact (triple_sq a b c _ _ _).trans (by linarith only [h1,h2,h3])

end
end Ericksen.Plane.RadialLift
