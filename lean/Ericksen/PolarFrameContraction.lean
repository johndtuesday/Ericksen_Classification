import Ericksen.PolarCofactorPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Cartesian Frame Phase Matrix Filter Topology

/-- A derivative of one matrix field, read against output vector u, input
vector v, and direction w. All three vectors are held fixed. -/
def matrixJetReading (M : V → Mat) (x u v w : V) : ℝ :=
  ∑ i, ∑ a, u i * v a * fderiv ℝ (fun z => M z i a) x w

private lemma contract_pair (b : Mat) (d : V) (g : gram b d) (nz : ∀ i, d i ≠ 0)
    (L K : V → ℝ) (hL : ∀ v, L v = ∑ s, v s * L (basisVector s))
    (hK : ∀ v, K v = ∑ s, v s * K (basisVector s)) :
    (∑ s, L (basisVector s) * K (basisVector s)) = ∑ i, L (b i) * K (b i) / d i := by
  let u : V := fun s => L (basisVector s)
  let v : V := fun s => K (basisVector s)
  have eq := congrArg (axisForm v) (ruler_expansion d b g nz u)
  simp only [map_sum, map_smul, smul_eq_mul, axisForm_apply] at eq
  change dotProduct u v = _
  rw [dotProduct_comm u]; change dot v u = _
  rw [←eq]
  apply Finset.sum_congr rfl; intro i _
  rw [hL (b i), hK (b i)]
  change ((u ⬝ᵥ b i) / d i) * (v ⬝ᵥ b i) = (b i ⬝ᵥ u) * (b i ⬝ᵥ v) / d i
  rw [dotProduct_comm u, dotProduct_comm v];ring

private lemma slot_one (M : V → Mat) (x u v w : V) :
    matrixJetReading M x u v w = ∑ s, u s * matrixJetReading M x (basisVector s) v w := by
  simp [matrixJetReading, basisVector, Finset.mul_sum, ite_mul, mul_assoc]

private lemma slot_two (M : V → Mat) (x u v w : V) :
    matrixJetReading M x u v w = ∑ s, v s * matrixJetReading M x u (basisVector s) w := by
  simp [matrixJetReading, basisVector, Finset.mul_sum, mul_ite, ite_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

private lemma slot_three (M : V → Mat) (x u v w : V) :
    matrixJetReading M x u v w = ∑ s, w s * matrixJetReading M x u v (basisVector s) := by
  unfold matrixJetReading
  have expand (i a : Fin 3) : fderiv ℝ (fun z => M z i a) x w =
      ∑ s, w s * fderiv ℝ (fun z => M z i a) x (basisVector s) := by
    conv_lhs => rw [← basis_sum w, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [expand]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro s _
  ring

private lemma basis_reading (M : V → Mat) (x : V) (i a j : Fin 3) :
    matrixJetReading M x (basisVector i) (basisVector a) (basisVector j) =
      partialD j (fun z => M z i a) x := by
  simp [matrixJetReading, basisVector, ite_mul, partialD]

/-- Resolving all three contracted indices into independent orthogonal
row and column frames divides by their squared lengths. The outer and
inner directions use the same row frame since they form a trace. -/
theorem column_trace_in_frames (M : V → Mat) (x : V) (R C : Mat) (r c : V)
    (gR : gram R r) (gC : gram C c) (nr : ∀ i, r i ≠ 0) (nc : ∀ a, c a ≠ 0) :
    columnTraceSquares M x =
      ∑ a, (∑ i, (∑ j, matrixJetReading M x (R i) (C a) (R j) *
        matrixJetReading M x (R j) (C a) (R i) / r j) / r i) / c a := by
  let T := matrixJetReading M x
  let E : Mat := basisVector
  let W (u v w : V) := T u v w * T w v u
  have row₃ (u v : V) : (∑ j, W u v (E j)) = ∑ j, W u v (R j) / r j :=
    contract_pair R r gR nr _ _ (slot_three M x u v) (fun z => slot_one M x z v u)
  have row₁ (v w : V) : (∑ i, W (E i) v w) = ∑ i, W (R i) v w / r i :=
    contract_pair R r gR nr _ _ (fun z => slot_one M x z v w) (slot_three M x w v)
  have col (u w : V) : (∑ a, W u (E a) w) = ∑ a, W u (C a) w / c a :=
    contract_pair C c gC nc _ _ (fun z => slot_two M x u z w) (fun z => slot_two M x w z u)
  have changeRows (v : V) : (∑ i, ∑ j, W (E i) v (E j)) =
      ∑ i, (∑ j, W (R i) v (R j) / r j) / r i := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [row₁]
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    simp only [←Finset.sum_div, row₃]
  unfold columnTraceSquares
  simp_rw [←basis_reading M x]
  change (∑ a, ∑ i, ∑ j, W (E i) (E a) (E j)) = _
  calc
    _ = ∑ i, ∑ j, ∑ a, W (E i) (E a) (E j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = ∑ a, (∑ i, ∑ j, W (E i) (C a) (E j)) / c a := by
      simp_rw [col, Finset.sum_div]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [changeRows]
      rfl

end
end Ericksen.Plane.Dilation
