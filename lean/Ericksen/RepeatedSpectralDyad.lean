import Ericksen.RepeatedProjector

namespace Ericksen.Repeated
open Matrix Ericksen.Local Ericksen.Local.Cartesian
noncomputable section

/-- Orthogonal diagonalization at a double root identifies the affine polynomial
in the full physical strain with the dyad of the simple column. -/
theorem simple_projector_dyad {U : Mat} {m s : ℝ} (distinct : m ≠ s) (orth : U.transpose*U=1) :
    simpleLineProjector m s (BlockStress.conjugate U (diagonal ![m,m,s])) =
      vecMulVec (fun i => U i 2) (fun i => U i 2) := by
  have row := mul_eq_one_comm.mp orth
  have nz := sub_ne_zero.mpr distinct.symm
  ext i j
  have gram := congrArg (fun M : Mat => M i j) row
  change (U*U.transpose) i j = (1 : Mat) i j at gram
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at gram
  change (s-m)⁻¹*(BlockStress.conjugate U (diagonal ![m,m,s]) i j) +
    (-(s-m)⁻¹*m)*(1 : Mat) i j = U i 2 * U j 2
  simp only [BlockStress.conjugate, Matrix.mul_apply, mul_diagonal, transpose_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two]
  rw [←gram]
  field_simp [nz, show (![m,m,s] : Fin 3 → ℝ) 2 = s from rfl] <;> ring

/-- A constant direction perpendicular to the local simple unit director
is an eigenvector of the repeated strain. No director beyond the point is chosen. -/
theorem repeated_plane_iff_perpendicular {U : Mat} {m s : ℝ} (distinct : m ≠ s)
    (orth : U.transpose*U=1) (e : V) :
    (BlockStress.conjugate U (diagonal ![m,m,s])).mulVec e = m • e ↔
    dot (fun i => U i 2) e = 0 := by
  rw [←projector_kernel_iff m s distinct, simple_projector_dyad distinct orth]
  let n : V := fun i => U i 2
  have unit : dotProduct n n=1 := by
    have col := congrArg (fun M : Mat => M 2 2) orth
    simpa [n,Matrix.mul_apply,dotProduct] using col
  have action : (vecMulVec n n).mulVec e=dot n e • n := by
    ext i
    change (∑ j,n i*n j*e j)=(∑ j,n j*e j)*n i
    rw [mul_comm,Finset.mul_sum];apply Finset.sum_congr rfl;intro _ _;ring
  change (vecMulVec n n).mulVec e=0 ↔ dot n e=0
  rw [action,smul_eq_zero]
  constructor
  · rintro (h|h);exact h
    simp [h] at unit
  · exact Or.inl

end
end Ericksen.Repeated
