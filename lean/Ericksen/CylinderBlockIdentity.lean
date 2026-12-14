import Ericksen.LogShearChart
import Ericksen.AngularSpectralReading

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Cartesian Meridian

/-- The fixed tensor adj(C) + b² C in source cylinder coordinates. -/
def cylinderResonanceTensor (a κ σ b : ℝ) : Mat :=
  let p := b^2*a^2*(1+σ^2+κ^2)
  diagonal ![p,p,a^4*κ^2+b^4]

theorem cylinder_block_adjugate_identity (a κ σ b : ℝ) :
    let L := logShearBlock a κ σ b
    (L.transpose*L).adjugate + b^2 • (L.transpose*L) = cylinderResonanceTensor a κ σ b := by
  intro L
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L,logShearBlock,cylinderResonanceTensor,diagonal_apply,mul_apply,Fin.sum_univ_three,
      Matrix.vecHead,Matrix.vecTail,transpose_apply] <;> ring

theorem cylinder_tensor_rotation_fixed (a κ σ b θ : ℝ) :
    BlockStress.conjugate (F3.rotation θ) (cylinderResonanceTensor a κ σ b) = cylinderResonanceTensor a κ σ b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BlockStress.conjugate,cylinderResonanceTensor,F3.rotation,mul_apply,Fin.sum_univ_three,
      diagonal_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,transpose_apply] <;>
    first | (ring; done) | linear_combination (b^2*a^2*(1+σ^2+κ^2)) * Real.sin_sq_add_cos_sq θ

/-- Orthogonal conjugation respects the adjugate pencil for either orientation. -/
theorem adjugate_pencil_conjugate (Q C : Mat) (hQ : Q.transpose*Q=1) (e : ℝ) :
    (BlockStress.conjugate Q C).adjugate + e • BlockStress.conjugate Q C =
      BlockStress.conjugate Q (C.adjugate + e • C) := by
  rw [BlockStress.adjugate_conj _ _ hQ]
  simp [BlockStress.conjugate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- The squared axial scale is a root of the spatial block's characteristic pencil. -/
theorem cylinder_axial_pencil_root (a κ σ b : ℝ) :
    let L := logShearBlock a κ σ b
    (L*L.transpose-b^2 • (1:Mat)).det=0 := by
  intro L
  simp [L,logShearBlock,det_fin_three,mul_apply,Fin.sum_univ_three,one_apply,
    pow_two,transpose_apply,Matrix.vecHead,Matrix.vecTail]

end
end Ericksen.Plane
