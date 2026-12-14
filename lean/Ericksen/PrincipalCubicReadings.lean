import Ericksen.PhysicalCubicForceRows

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A fixed orthogonal change of axes carries the entire centered cubic
force row to the row computed from the transformed gradients and tensors. -/
theorem cubic_row_change_of_frame (Q:Mat) (orth:Q.transpose*Q=1) (s t:V) (B C:Mat) :
    BlockStress.conjugate Q (cubicForceRow s t B C)=
      cubicForceRow (Q.mulVec s) (Q.mulVec t) (BlockStress.conjugate Q B) (BlockStress.conjugate Q C) := by
  have dyad (a b:V):Q*vecMulVec a b*Q.transpose=vecMulVec (Q.mulVec a) (Q.mulVec b):=by
    ext i j;simp [mulVec,dotProduct,mul_apply,vecMulVec,Fin.sum_univ_three];ring
  have act (M:Mat) (v:V):(Q*M*Q.transpose).mulVec (Q.mulVec v)=Q.mulVec (M.mulVec v):=by
    rw [mulVec_mulVec,Matrix.mul_assoc (Q*M),orth,mul_one,mulVec_mulVec]
  simp only [BlockStress.conjugate,cubicForceRow,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,dyad,act]

/-- Unit volume gives reciprocal eigenvalues for the adjugate in the
same marked principal frame, including at repeated stretches. -/
theorem reciprocal_principal_frame {Q B:Mat} (orth:Q.transpose*Q=1) {d:V}
    (diag:BlockStress.conjugate Q B=Matrix.diagonal d) (vol:B.det=1) :
    BlockStress.conjugate Q B.adjugate=Matrix.diagonal (fun i=>(d i)⁻¹) := by
  have prod:∏ i,d i=1:=by
    have r:=congrArg Matrix.det diag;have q:=BlockStress.det_square Q orth
    simp only [BlockStress.conjugate,det_mul,det_transpose,vol,mul_one,det_diagonal,q] at r;exact r.symm
  rw [←BlockStress.adjugate_conj Q B orth,diag,adjugate_diagonal];apply congrArg Matrix.diagonal;funext i
  have eq: d i*(∏ j∈Finset.univ.erase i,d j)=1:=(Finset.mul_prod_erase _ _ (Finset.mem_univ i)).trans prod
  have nd:d i≠0:=by intro h;simp [h] at eq
  rw [inv_eq_one_div,eq_div_iff nd];simpa only [mul_comm] using eq

/-- The two real symmetric rows give the paper's complex principal-frame
equation for every pair, including a repeated pair. The argument only
divides by the nonzero principal squared stretches. -/
theorem principal_complex_cubic {s t:V} {d:V} (nz:∀ i,d i≠0)
    (realRow:(cubicForceRow s t (Matrix.diagonal d) (Matrix.diagonal fun i=>(d i)⁻¹)).transpose=
      cubicForceRow s t (Matrix.diagonal d) (Matrix.diagonal fun i=>(d i)⁻¹))
    (imagRow:(cubicForceRow s t (-(Matrix.diagonal fun i=>(d i)⁻¹)) (Matrix.diagonal d)).transpose=
      cubicForceRow s t (-(Matrix.diagonal fun i=>(d i)⁻¹)) (Matrix.diagonal d)) :
    ∀ i j:Fin 3,((d j:ℂ)-d i)*(1+Complex.I/((d i:ℂ)*d j))*complexReading s t i*complexReading s t j=0 := by
  intro i j
  have r:=congrFun (congrFun realRow j) i
  have m:=congrFun (congrFun imagRow j) i
  simp only [transpose_apply,cubicForceRow,Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply,neg_mulVec,mulVec_diagonal,Pi.neg_apply] at r m
  have di:(d i:ℂ)≠0:=by exact_mod_cast (nz i)
  have dj:(d j:ℂ)≠0:=by exact_mod_cast (nz j)
  have coeff:((d j:ℂ)-d i)*(1+Complex.I/((d i:ℂ)*d j))=
      ((d j:ℂ)-d i)-Complex.I*((((d j)⁻¹:ℝ):ℂ)-(((d i)⁻¹:ℝ):ℂ)):=by
    push_cast;field_simp [di,dj];ring
  rw [coeff];apply Complex.ext <;>
    simp [complexReading,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>
    first | linear_combination r | linear_combination m
end
end Ericksen.Variable
