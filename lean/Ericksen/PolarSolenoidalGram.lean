import Ericksen.CartesianFlux
import Ericksen.TranslationShear

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Frame Phase Matrix Compatibility

private lemma partial_sum (u : Fin 3 → V → ℝ) {x : V}
    (du : ∀ a, DifferentiableAt ℝ (u a) x) (i : Fin 3) :
    partialD i (fun z => ∑ a, u a z) x = ∑ a, partialD i (u a) x := by
  simp [partialD, fderiv_sum (fun a _ => du a), ContinuousLinearMap.sum_apply]

private lemma partial_product (u v : V → ℝ) {x : V}
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) (i : Fin 3) :
    partialD i (fun z => u z * v z) x =
      partialD i u x * v x + u x * partialD i v x := by
  simp [partialD, fderiv_mul du dv]; ring

private lemma partial_diff {u : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    DifferentiableAt ℝ (partialD i u) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private lemma partial_swap {u : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    partialD i (partialD j u) x = partialD j (partialD i u) x := by
  simpa [partialD, along, bracket, sub_eq_zero] using
    commutes_on_scalar (fun _ => basisVector i) (fun _ => basisVector j) u x h
      (differentiableAt_const _) (differentiableAt_const _)

/-- The convective derivative of one Cartesian column along itself. -/
def columnAcceleration (v : V → V) (x : V) (i : Fin 3) : ℝ :=
  ∑ j, partialD j (fun z => v z i) x * v x j

/-- The derivative cross-contraction of the columns of a matrix field. -/
def columnTraceSquares (M : V → Mat) (x : V) : ℝ :=
  ∑ a, ∑ i, ∑ j, partialD j (fun z => M z i a) x * partialD i (fun z => M z j a) x

/-- The row divergence of the Gram stress is the sum of the column
accelerations at a point where each differentiable column is divergence free. -/
theorem solenoidal_gram_divergence (M : V → Mat) {x : V}
    (reg : ∀ i a, DifferentiableAt ℝ (fun z => M z i a) x)
    (zeroDiv : ∀ a, vectorDiv (fun z i => M z i a) x = 0) (i : Fin 3) :
    divergence (fun z => M z * (M z).transpose) x i =
      ∑ a, columnAcceleration (fun z k => M z k a) x i := by
  change (∑ j, partialD j (fun z => ∑ a, M z i a * M z j a) x) = _
  simp_rw [partial_sum _ (fun a => (reg i a).mul (reg _ a))]
  simp_rw [partial_product _ _ (reg i _) (reg _ _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + M x i a * vectorDiv (fun z k => M z k a) x = _
  rw [zeroDiv, mul_zero, add_zero]; rfl

/-- The divergence of the convective derivative is the trace of the
squared column Jacobian for a C² column with divergence zero on a neighborhood. -/
theorem solenoidal_acceleration_divergence (v : V → V) {x : V}
    (reg : ∀ i, ContDiffAt ℝ 2 (fun z => v z i) x)
    (zeroDiv : vectorDiv v =ᶠ[𝓝 x] fun _ => 0) :
    vectorDiv (columnAcceleration v) x =
      ∑ i, ∑ j, partialD j (fun z => v z i) x * partialD i (fun z => v z j) x := by
  have vanish (j : Fin 3) : (∑ i, partialD j (partialD i (fun z => v z i)) x) = 0 := by
    rw [← partial_sum _ (fun i => partial_diff (reg i) i)]
    change fderiv ℝ (vectorDiv v) x (basisVector j) = 0
    rw [zeroDiv.fderiv_eq (𝕜 := ℝ)]; simp
  unfold vectorDiv columnAcceleration
  simp_rw [partial_sum _ (fun j => (partial_diff (reg _) j).mul ((reg j).differentiableAt (by norm_num)))]
  simp_rw [partial_product _ _ (partial_diff (reg _) _) ((reg _).differentiableAt (by norm_num))]
  simp only [Finset.sum_add_distrib]
  suffices hz : (∑ i, ∑ j, partialD i (partialD j (fun z => v z i)) x * v x j) = 0 by rw [hz, zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro j _
  simp_rw [partial_swap (reg _) _ j]
  rw [← Finset.sum_mul, vanish, zero_mul]

/-- A pressure balancing the Gram stress of C² solenoidal columns has
Laplacian equal to their derivative cross-contraction. All field hypotheses
are local to the mark. The pressure has only the regularity in its balance law. -/
theorem solenoidal_gram_pressure (M : V → Mat) (p : V → ℝ) {x : V}
    (reg : ∀ᶠ z in 𝓝 x, ∀ i a, ContDiffAt ℝ 2 (fun u => M u i a) z)
    (zeroDiv : ∀ᶠ z in 𝓝 x, ∀ a, vectorDiv (fun u i => M u i a) z = 0)
    (bal : pressureBalances (fun z => M z * (M z).transpose) p x) :
    shearLaplacian p x = columnTraceSquares M x := by
  let v (a : Fin 3) : V → V := fun z i => M z i a
  have eq (i : Fin 3) : partialD i p =ᶠ[𝓝 x] fun z => ∑ a, columnAcceleration (v a) z i := by
    filter_upwards [reg, zeroDiv, bal] with z h d b
    exact (b.2 i).symm.trans (solenoidal_gram_divergence M (fun k a => (h k a).differentiableAt (by norm_num)) d i)
  have dif (a i : Fin 3) : DifferentiableAt ℝ (fun z => columnAcceleration (v a) z i) x :=
    DifferentiableAt.sum fun j _ => (partial_diff (reg.self_of_nhds i a) j).mul
      ((reg.self_of_nhds j a).differentiableAt (by norm_num))
  unfold shearLaplacian
  calc
    _ = ∑ i, ∑ a, partialD i (fun z => columnAcceleration (v a) z i) x := by
      apply Finset.sum_congr rfl; intro i _
      exact (DFunLike.congr_fun ((eq i).fderiv_eq (𝕜 := ℝ)) _).trans (partial_sum _ (fun a => dif a i) i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      exact solenoidal_acceleration_divergence (v a) (fun i => reg.self_of_nhds i a) (zeroDiv.mono fun _ h => h a)

end
end Ericksen.Plane.Dilation
