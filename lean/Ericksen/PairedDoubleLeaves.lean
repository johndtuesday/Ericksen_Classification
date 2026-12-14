import Ericksen.PhysicalDoubleLeaves
import Ericksen.PhysicalSpeedBounds

namespace Ericksen.Repeated
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A positive spatial spectrum on the physical germ supplies the material
Gram spectrum there. The orthogonal diagonalizers are chosen pointwise. -/
theorem material_spectrum_of_current (c : Chart) (d : V) (pos : ∀ i, 0 < d i)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords), ∃ Q : Mat, Q.transpose * Q = 1 ∧
      spatialB c y = BlockStress.conjugate Q (diagonal d)) :
    ∀ᶠ x in 𝓝 c.base.coords, ∃ U : Mat, U.transpose * U = 1 ∧
      pullMetric (placed c) x = BlockStress.conjugate U (diagonal d) := by
  let f := placed c
  let D := diagonal (fun i => Real.sqrt (d i))
  have square : D * D = diagonal d := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i
    exact Real.mul_self_sqrt (pos i).le
  have src := c.openSource.mem_nhds c.hasBase
  have ct : Tendsto f (𝓝 c.base.coords) (𝓝 (f c.base.coords)) :=
    (c.smooth.contDiffAt src).continuousAt.tendsto
  filter_upwards [src, ct.eventually spec] with x hx h
  obtain ⟨Q, ort, strain⟩ := h
  change (let A := gradient c.place (c.inverse (c.place ⟨x⟩)).coords; A * A.transpose) = _ at strain
  rw [c.leftInv _ hx] at strain
  have j : jac f x * (jac f x).transpose = BlockStress.conjugate Q (diagonal d) := strain
  obtain ⟨W, wo, fac⟩ := spectral_rotation_factor d pos _ _ ort j
  change Q * D * W = jac f x at fac
  refine ⟨W.transpose, by rw [transpose_transpose, mul_eq_one_comm.mp wo], ?_⟩
  have df : DifferentiableAt ℝ f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by decide)
  change (chartJac f x).transpose * chartJac f x = _
  rw [chartJac_eq df]
  calc
    _ = W.transpose * (D * (Q.transpose * Q) * D) * W := by
      simp only [←fac, transpose_mul, show D.transpose = D from diagonal_transpose _, Matrix.mul_assoc]
    _ = _ := by rw [ort, mul_one, square]; simp [BlockStress.conjugate]

/-- Both physical developments have regular repeated-plane leaves and a
pointwise null direction for their shape, from one spatial spectral germ. -/
theorem physical_paired_double_leaves (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0 < m) (ps : 0 < s) (ds : m ≠ s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords), ∃ Q : Mat, Q.transpose * Q = 1 ∧
      spatialB c y = BlockStress.conjugate Q (diagonal ![m,m,s])) :
    doubleLeafGerm (spatialB c) m s (placed c c.base.coords) ∧
    doubleLeafGerm (pullMetric (placed c)) m s c.base.coords := by
  have pos : ∀ i : Fin 3, 0 < (![m,m,s] : V) i := by
    intro i; fin_cases i <;> first | exact pm | exact ps
  exact ⟨physical_current_double_leaves c inc pm ps ds spec,
    physical_material_double_leaves c inc pm ps ds (material_spectrum_of_current c _ pos spec)⟩

end
end Ericksen.Repeated
