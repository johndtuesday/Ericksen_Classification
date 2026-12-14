import Ericksen.InteriorEstimate

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private theorem eventually_mem_half_ball (p : Space) :
    ∀ᶠ L : ℝ in atTop, p ∈ fiveBall (L/2) := by
  filter_upwards [eventually_gt_atTop (2*fiveLength p)] with L hL
  have h : fiveLength p < L/2 := by linarith
  have nn : 0 ≤ fiveLength p := Real.sqrt_nonneg _
  have s := sq_lt_sq' (by linarith : -(L/2) < fiveLength p) h
  change (radius p.1)^2 + p.2^2 < (L/2)^2
  simpa only [fiveLength,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using s

/-- A uniform centered mean-square bound and a scale-independent interior
Hölder estimate force equality at every pair of continuity points.
The centering constant may vary arbitrarily with the radius. -/
theorem equal_at_continuity_points (est : interiorMeanHolder)
    {lo hi : ℝ} (hlo : 0 < lo) (order : lo ≤ hi)
    {B : Space → Space →ₗ[ℝ] Space} {u : Space → ℝ} {D : Space → Space}
    (coeff : EllipticField B lo hi) (weak : WeakSolution B u D)
    (center : ℝ → ℝ) {M : ℝ}
    (mean : ∀ L : ℝ, 0 < L →
      (∫ x in fiveBall L, (u x - center L)^2) / volume.real (fiveBall L) ≤ M)
    {p q : Space} (hp : ContinuousAt u p) (hq : ContinuousAt u q) : u p = u q := by
  obtain ⟨K,α,hK,hα,holder⟩ := est lo hi hlo order
  let d := fiveLength (p-q)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ratio : Tendsto (fun L : ℝ => d/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have powlim : Tendsto (fun L : ℝ => (d/L)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const (0:ℝ) α (Or.inr hα.le)).tendsto.comp ratio
  have lim : Tendsto (fun L : ℝ => K*(d/L)^α*Real.sqrt M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K)).mul powlim).mul_const (Real.sqrt M)
  have le : |u p-u q| ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_mem_half_ball p,eventually_mem_half_ball q] with L hL hbp hbq
    exact (holder B u D coeff weak L (center L) hL p hbp q hbq hp hq).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mean L hL))
        (mul_nonneg hK (Real.rpow_nonneg (div_nonneg hd hL.le) _)))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

private def sectionPoint (y : P) : Space := (fun i => if i = 0 then y 0 else 0,y 1)

private theorem section_coords {y : P} (hy : 0 < y 0) :
    (![radius (sectionPoint y).1,(sectionPoint y).2] : P) = y := by
  have r : radius (sectionPoint y).1 = y 0 := by
    simp [sectionPoint,radius,Fin.sum_univ_four,Real.sqrt_sq_eq_abs,abs_of_pos hy]
  ext i
  fin_cases i
  · exact r
  · rfl

private theorem section_continuous {ψ : P → ℝ} (hψ : ContinuousOn ψ {y | 0 < y 0})
    {y : P} (hy : 0 < y 0) : ContinuousAt (scalarLift ψ) (sectionPoint y) := by
  have op : IsOpen {q : P | 0 < q 0} := isOpen_lt continuous_const (continuous_apply _)
  have cr : Continuous (fun p : Space => (![radius p.1,p.2] : P)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [radius] <;> fun_prop
  apply ContinuousAt.comp_of_eq (hψ.continuousAt (op.mem_nhds hy)) cr.continuousAt
  exact section_coords hy

/-- Pointwise constancy on the positive half-plane follows from equality
at all continuity points of the specified Cartesian representative. -/
theorem phase_constant_of_equal_continuity_values {ψ : P → ℝ} (hψ : ContinuousOn ψ {y | 0 < y 0})
    (equal : ∀ p q : Space, ContinuousAt (scalarLift ψ) p → ContinuousAt (scalarLift ψ) q →
      scalarLift ψ p = scalarLift ψ q) : ∃ c : ℝ, EqOn ψ (fun _ => c) {y | 0 < y 0} := by
  let y₀ : P := ![1,0]
  have h₀ : 0 < y₀ 0 := by norm_num [y₀]
  refine ⟨ψ y₀,fun y hy => ?_⟩
  have h := equal _ _ (section_continuous hψ (show 0 < y 0 from hy)) (section_continuous hψ h₀)
  simpa only [scalarLift,section_coords (show 0 < y 0 from hy),section_coords h₀] using h

/-- The smooth-coefficient half-plane Liouville conclusion under exactly the
archived quotient hypotheses and one explicit external analytic proposition.
No elliptic regularity theorem is introduced as an axiom. -/
theorem weighted_liouville_of_interior_estimate (est : interiorMeanHolder)
    (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (lo H C : ℝ)
    (hlo : 0 < lo) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (entries : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (grad : halfPlaneGradientBound ψ C)
    (eqn : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
      (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0) :
    ∃ c : ℝ, EqOn ψ (fun _ => c) {y | 0 < y 0} := by
  let y₀ : P := ![1,0]
  have h₀ : 0 < y₀ 0 := by norm_num [y₀]
  have coeff := lifted_ellipticity hH (fun i j => (ha i j).continuousOn) entries lower
  have weak := lifted_weak_solution hH hC ha hψ (fun y hy i j => (entries y hy i j).2) grad eqn
  have order : lo ≤ 2*H := by
    have h := lower y₀ h₀ ![1,0]
    simp [Fin.sum_univ_two] at h
    linarith [(le_abs_self (A y₀ 0 0)).trans (entries y₀ h₀ 0 0).2]
  refine ⟨ψ y₀,fun y hy => ?_⟩
  have eq := equal_at_continuity_points est hlo order coeff weak
    (fun L => ψ ![L,0]) (fun _ hL => centered_ball_average hC hψ grad hL)
    (section_continuous hψ.continuousOn (show 0 < y 0 from hy))
    (section_continuous hψ.continuousOn h₀)
  simpa only [scalarLift,section_coords (show 0 < y 0 from hy),section_coords h₀] using eq

end
end Ericksen.Plane.RadialLift
