import Ericksen.PrincipalSpectrumReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Conjugation by the transpose undoes an orthogonal principal-frame
reading, with rows used as physical eigenvectors. -/
theorem restore_frame_diagonal {B Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (diag : BlockStress.conjugate Q B = diagonal d) :
    B = BlockStress.conjugate Q.transpose (diagonal d) := by
  rw [←diag]; simp only [BlockStress.conjugate,transpose_transpose,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Q.transpose Q,orth,one_mul,mul_one]

/-- Reconstruction of a diagonal tensor is the weighted sum of the
actual Cartesian row projectors. -/
theorem frame_dyad_sum (Q : Mat) (d : V) :
    BlockStress.conjugate Q.transpose (diagonal d) = ∑ i, d i • axialTensor 0 1 (Q i) := by
  ext j k
  simp [BlockStress.conjugate,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.sum_apply,
    axialTensor,Fin.sum_univ_three]; ring

/-- When the normal principal value is simple, the first principal
projector fixes every vector in its eigenspace and the other two kill it. -/
theorem simple_principal_indicators {B Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (diag : BlockStress.conjugate Q B = diagonal d) (gap : ∀ i, i ≠ 0 → d i ≠ d 0)
    {v : V} (eig : B.mulVec v = d 0 • v) :
    ∀ i : Fin 3, (axialTensor 0 1 (Q i)).mulVec v = if i=0 then v else 0 := by
  have de : (diagonal d).mulVec (Q.mulVec v) = d 0 • Q.mulVec v := by
    rw [←diag,mulVec_mulVec]; simp only [BlockStress.conjugate,Matrix.mul_assoc,orth,mul_one]
    rw [←mulVec_mulVec,eig,mulVec_smul]
  have zero (i : Fin 3) (hi : i ≠ 0) : dot (Q i) v=0 := by
    have eq := congrFun de i
    change _ = d 0 * dot (Q i) v at eq
    rw [mulVec_diagonal] at eq
    change d i * dot (Q i) v = _ at eq
    exact (mul_eq_zero.mp (show (d i-d 0)*dot (Q i) v=0 by linarith)).resolve_left (sub_ne_zero.mpr (gap i hi))
  intro i
  rw [line_projector_column]
  split_ifs with hi
  · subst i
    have back : Q.transpose.mulVec (Q.mulVec v) = v := by rw [mulVec_mulVec,orth,one_mulVec]
    ext k
    have sum := congrFun back k
    change (∑ j,Q j k*dot (Q j) v) = v k at sum
    simpa [Fin.sum_univ_three,zero 1 (by decide),zero 2 (by decide),mul_comm] using sum
  · rw [zero i hi,zero_smul]

/-- A unit normal fixed by a rank-one unit projector has that same
projector, independently of its sign. -/
theorem unit_fixed_dyad {n m : V} (nn : dot n n=1) (mm : dot m m=1)
    (fix : (axialTensor 0 1 m).mulVec n=n) : axialTensor 0 1 m=axialTensor 0 1 n := by
  rw [line_projector_column] at fix
  let k := dot m n
  have eq : k • m=n := fix
  have sq := nn
  rw [←eq] at sq
  change dotProduct (k • m) (k • m)=1 at sq
  rw [smul_dotProduct,dotProduct_smul] at sq
  change k*(k*dot m m)=1 at sq
  rw [mm,mul_one] at sq
  rw [←eq]; ext i j
  simp [axialTensor]; linear_combination -(m i*m j)*sq

end
end Ericksen.Variable
