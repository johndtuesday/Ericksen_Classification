import Ericksen.Cartesian

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian

def Motion.pushStress (h : Motion) (T : V → Mat) (y : V) :=
  h.Q * T (h.undo y) * h.Q.transpose

private lemma div_row (T : V → Mat) (x : V) (i : Fin 3)
    (hd : DifferentiableAt ℝ (fun v => T v i) x) :
    divergence T x i = Matrix.trace (jac (fun v => T v i) x) := by
  apply Finset.sum_congr rfl
  intro j _
  have h := ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) h

private lemma transformedRow (h : Motion) (T : V → Mat) (i : Fin 3) :
    (fun x => h.pushStress T x i) = h.Q.mulVec ∘
      (fun x => ∑ a, h.Q i a • T x a) ∘ h.undo := by
  funext x b
  change (h.Q * T (h.undo x) * h.Q.transpose) i b = _
  simp only [Matrix.mul_apply, transpose_apply, Function.comp_apply, mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply mul_comm

/-- Under a fixed orthogonal change of Cartesian frame, row-wise divergence
of a spatial stress transforms as a vector, including for reflections. -/
theorem divergence_pushStress (h : Motion) (T : V → Mat) (y : V)
    (hd : ∀ a, DifferentiableAt ℝ (fun x => T x a) (h.undo y)) :
    divergence (h.pushStress T) y = h.Q.mulVec (divergence T (h.undo y)) := by
  funext i
  let x := h.undo y
  let row := fun x => ∑ a, h.Q i a • T x a
  have hrow : DifferentiableAt ℝ row x :=
    DifferentiableAt.sum fun a _ => (hd a).const_smul _
  have hQ : Differentiable ℝ h.Q.mulVec := by
    simpa only [← linear_apply] using (linear h.Q).differentiable
  have pushD : DifferentiableAt ℝ (fun t => h.pushStress T t i) y := by
    rw [transformedRow]
    exact (hQ _).comp y (hrow.comp y (h.undo_deriv y).differentiableAt)
  rw [div_row _ _ _ pushD, transformedRow]
  change Matrix.trace (jac (h.Q.mulVec ∘ row ∘ h.undo) y) = _
  rw [jac_comp _ _ _ (hQ _) (hrow.comp y (h.undo_deriv y).differentiableAt),
    jac_comp _ _ _ hrow (h.undo_deriv y).differentiableAt, jac_linear, h.jac_undo,
    ← Matrix.mul_assoc, trace_mul_cycle, h.orthogonal, one_mul]
  have eq : jac row x = ∑ a, h.Q i a • jac (fun t => T t a) x := by
    ext b j
    simp [jac, row, fderiv_sum (fun a _ => (hd a).const_smul (h.Q i a)),
      fderiv_const_smul (hd _) _, ContinuousLinearMap.sum_apply, Matrix.sum_apply, x]
  change Matrix.trace (jac row x) = _
  rw [eq, trace_sum]
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_smul, ← div_row _ _ _ (hd a)]
  rfl

private lemma pressure_coord (h : Motion) (p : V → ℝ) (y : V)
    (hd : DifferentiableAt ℝ p (h.undo y)) (i : Fin 3) :
    fderiv ℝ (p ∘ h.undo) y (basisVector i) =
    (h.Q.mulVec (fun a => fderiv ℝ p (h.undo y) (basisVector a))) i := by
  rw [fderiv_comp y hd (h.undo_deriv y).differentiableAt, ContinuousLinearMap.comp_apply,
    (h.undo_deriv y).fderiv, linear_apply]
  let v := h.Q.transpose.mulVec (basisVector i)
  change fderiv ℝ p (h.undo y) v = _
  conv_lhs => rw [← basis_sum v]
  simp [v, Matrix.mulVec, dotProduct, basisVector, map_sum, map_smul]

/-- Transport a local pressure with a fixed current-space motion. -/
theorem pressure_pushStress (h : Motion) (T S : V → Mat) (x : V)
    (agree : S =ᶠ[𝓝 (h.act x)] h.pushStress T)
    (smooth : ∀ᶠ y in 𝓝 x, ∀ a, DifferentiableAt ℝ (fun v => T v a) y)
    (p : V → ℝ) (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y ∧
      ∀ i, divergence T y i = fderiv ℝ p y (basisVector i)) :
    ∀ᶠ y in 𝓝 (h.act x), DifferentiableAt ℝ (p ∘ h.undo) y ∧
      ∀ i, divergence S y i = fderiv ℝ (p ∘ h.undo) y (basisVector i) := by
  have hc : Tendsto h.undo (𝓝 (h.act x)) (𝓝 x) := by
    simpa only [h.undo_act] using (h.undo_deriv (h.act x)).continuousAt.tendsto
  filter_upwards [hc smooth, hc hp, eventually_eventually_nhds.mpr agree] with y hT hp he
  change ∀ a, DifferentiableAt ℝ (fun v => T v a) (h.undo y) at hT
  obtain ⟨dp,eq⟩ := hp
  refine ⟨dp.comp y (h.undo_deriv y).differentiableAt, fun i => ?_⟩
  have d : divergence S y i = divergence (h.pushStress T) y i := by
    apply Finset.sum_congr rfl
    intro j _
    have hj := he.mono fun v hv => congrArg (fun M : Mat => M i j) hv
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) (Filter.EventuallyEq.fderiv_eq hj)
  rw [d, divergence_pushStress h T y hT, pressure_coord h p y dp i, funext eq]

end
end Ericksen.Local
