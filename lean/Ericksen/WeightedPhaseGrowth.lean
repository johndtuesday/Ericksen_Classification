import Ericksen.PhaseSymbol
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Ericksen.Plane
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- The differential hypothesis in H.6.2, in the physical (r,z) coordinates. -/
def halfPlaneGradientBound (ψ : P → ℝ) (C : ℝ) : Prop :=
  ∀ y : P, 0 < y 0 →
    (∑ i : Fin 2, (fderiv ℝ ψ y (basisVector i)) ^ 2) ≤ (C / y 0) ^ 2

private theorem partial_le {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (grad : halfPlaneGradientBound ψ C) (y : P) (hy : 0 < y 0) (i : Fin 2) :
    |fderiv ℝ ψ y (basisVector i)| ≤ C / y 0 := by
  have term := Finset.single_le_sum
    (f := fun j : Fin 2 => (fderiv ℝ ψ y (basisVector j))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hC hy.le)).mp
    (by rw [sq_abs]; exact term.trans (grad y hy))

private theorem diff_at {ψ : P → ℝ} (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0})
    (y : P) (hy : 0 < y 0) : DifferentiableAt ℝ ψ y :=
  hψ.differentiableAt ((isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy)

private theorem line_bound {f v : ℝ → ℝ} {K : ℝ} (hf : ∀ t, HasDerivAt f (v t) t)
    (bound : ∀ t, |v t| ≤ K) (a b : ℝ) : |f b - f a| ≤ K * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => (Real.norm_eq_abs _).symm ▸ bound t)
      (mem_univ a) (mem_univ b)

/-- At constant positive radius the phase is (C/r)-Lipschitz in height. -/
theorem phase_axial_difference {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    |ψ ![r,b] - ψ ![r,a]| ≤ (C/r) * |b-a| := by
  let path : ℝ → P := fun t => ![r,t]
  have dp (t : ℝ) : HasDerivAt path (basisVector 1) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [path, basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  exact line_bound (f := ψ ∘ path)
    (fun t => (diff_at hψ (path t) hr).hasFDerivAt.comp_hasDerivAt t (dp t))
    (fun t => partial_le hC grad (path t) hr 1) a b

/-- In logarithmic radius, at fixed height, the phase is C-Lipschitz. -/
theorem phase_log_radial_difference {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (a b z : ℝ) :
    |ψ ![Real.exp b,z] - ψ ![Real.exp a,z]| ≤ C * |b-a| := by
  let path : ℝ → P := fun t => ![Real.exp t,z]
  have dp (t : ℝ) : HasDerivAt path (Real.exp t • basisVector 0) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [path, basisVector] <;> first | exact Real.hasDerivAt_exp _ | exact hasDerivAt_const _ _
  apply line_bound (f := ψ ∘ path)
    (fun t => (diff_at hψ (path t) (Real.exp_pos t)).hasFDerivAt.comp_hasDerivAt t (dp t))
  intro t
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos t)]
  have h := partial_le hC grad (path t) (Real.exp_pos t) 0
  exact (le_div_iff₀ (Real.exp_pos t)).mp h |>.trans_eq' (mul_comm _ _)

/-- Moving axially at radius L, then radially, gives the manuscript's reference
estimate uniformly for every positive L, including arbitrarily small radii. -/
theorem phase_log_growth {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {r L z : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hz : |z| ≤ L) :
    |ψ ![r,z] - ψ ![L,0]| ≤ C * (1 + Real.log (L/r)) := by
  have hL := hr.trans_le hrL
  have radial := phase_log_radial_difference hC hψ grad (Real.log L) (Real.log r) z
  rw [Real.exp_log hr, Real.exp_log hL, abs_of_nonpos (sub_nonpos.mpr
    (Real.log_le_log hr hrL))] at radial
  have axial := phase_axial_difference hC hψ grad hL 0 z
  rw [sub_zero] at axial
  have hax : |ψ ![L,z] - ψ ![L,0]| ≤ C := axial.trans
    ((mul_le_mul_of_nonneg_left hz (div_nonneg hC hL.le)).trans_eq (div_mul_cancel₀ _ hL.ne'))
  have triangle := abs_sub_le (ψ ![r,z]) (ψ ![L,z]) (ψ ![L,0])
  rw [Real.log_div hL.ne' hr.ne']
  linarith

end
end Ericksen.Plane
