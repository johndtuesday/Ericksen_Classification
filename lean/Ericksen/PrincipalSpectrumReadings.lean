import Ericksen.RegularPhysicalForceProfiles

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The determinant and the two measured invariants in an orthogonal
principal frame, with no ordering or simplicity requirement. -/
theorem diagonal_spectral_readings {B Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (diag : BlockStress.conjugate Q B = diagonal d) :
    B.det = d 0 * d 1 * d 2 ∧ tracePair B 0 = d 0 + d 1 + d 2 ∧
      tracePair B 1 = d 0*d 1 + d 0*d 2 + d 1*d 2 := by
  have det := congrArg Matrix.det diag
  have pair := (BlockStress.pair_conj Q B orth).symm.trans (congrArg tracePair diag)
  have s := congrFun pair 0
  have t := congrFun pair 1
  simp only [BlockStress.conjugate,det_mul,det_transpose,det_diagonal,Fin.prod_univ_three] at det
  refine ⟨?_,?_,?_⟩
  · linear_combination det - B.det * (BlockStress.det_square Q orth)
  · simpa [tracePair,tr,Fin.sum_univ_three] using s
  · simpa [tracePair,tr,adjugate_fin_three,Fin.sum_univ_three,Matrix.diagonal,add_comm,add_left_comm,add_assoc,mul_comm] using t

/-- Undo a principal-frame change and recover each actual physical
eigenvector. Its Euclidean squared length is one. -/
theorem principal_frame_row {B Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (diag : BlockStress.conjugate Q B = diagonal d) (i : Fin 3) :
    dot (Q i) (Q i) = 1 ∧ B.mulVec (Q i) = d i • Q i := by
  have row := mul_eq_one_comm.mp orth
  have back : Q.transpose * (diagonal d) = B * Q.transpose := by
    rw [←diag]; simp only [BlockStress.conjugate,←Matrix.mul_assoc,orth,one_mul]
  refine ⟨?_,?_⟩
  · simpa [dot,Matrix.mul_apply] using congrArg (fun A : Mat => A i i) row
  ext k
  change (B*Q.transpose) k i = d i * Q i k
  rw [←back,Matrix.mul_diagonal]; exact mul_comm _ _

/-- Put a specified eigenvalue first and sort the two other eigenvalues.
The rows remain orthonormal even when the specified eigenvalue is repeated. -/
theorem ordered_normal_principal_frame {B : Mat} (sym : B.transpose=B) {v : V} (nz : v≠0)
    {a : ℝ} (eig : B.mulVec v = a • v) :
    ∃ (Q : Mat) (b e : ℝ), b ≤ e ∧ Q.transpose*Q=1 ∧
      BlockStress.conjugate Q B=diagonal ![a,b,e] := by
  obtain ⟨Q,d,orth,diag⟩ := cartesian_principal_frame B sym
  have live : Q.mulVec v ≠ 0 := by
    intro zero; apply nz
    have eq := congrArg Q.transpose.mulVec zero
    simpa only [mulVec_mulVec,orth,one_mulVec,mulVec_zero] using eq
  obtain ⟨k,ne⟩ : ∃ i, Q.mulVec v i ≠ 0 := by by_contra! h; exact live (funext h)
  have act : (diagonal d).mulVec (Q.mulVec v) = a • Q.mulVec v := by
    rw [←diag,mulVec_mulVec]; simp only [BlockStress.conjugate,Matrix.mul_assoc,orth,mul_one]
    rw [←mulVec_mulVec,eig,mulVec_smul]
  have same : d k=a := mul_right_cancel₀ ne (by simpa [mulVec_diagonal,mul_comm] using congrFun act k)
  let σ := Equiv.swap (0 : Fin 3) k
  have fst : d (σ 0)=a := by simpa [σ] using same
  obtain ⟨oq,hq⟩ := relabel_principal_frame orth diag σ
  let d' := d ∘ σ
  by_cases order : d' 1 ≤ d' 2
  · refine ⟨_,_,_,order,oq,hq.trans (congrArg diagonal ?_)⟩
    ext i; fin_cases i <;> first | exact fst | rfl
  let τ := Equiv.swap (1 : Fin 3) 2
  obtain ⟨or',hr⟩ := relabel_principal_frame oq hq τ
  refine ⟨_,d' 2,d' 1,le_of_not_ge order,or',hr.trans (congrArg diagonal ?_)⟩
  ext i; fin_cases i <;> simp +decide [τ,Equiv.swap_apply_def,d',Function.comp_def, fst,Matrix.cons_val_two]

end
end Ericksen.Variable
