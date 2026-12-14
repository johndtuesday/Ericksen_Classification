import Ericksen.SixConstitutiveGerms

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A real symmetric Cartesian strain admits a pointwise orthogonal
principal basis. The theorem constructs the basis without any smooth
choice of principal directions. -/
theorem cartesian_principal_frame (B:Mat) (sym:B.transpose=B) :
    ∃ (Q:Mat) (d:V),Q.transpose*Q=1 ∧ BlockStress.conjugate Q B=Matrix.diagonal d := by
  have herm:B.IsHermitian:=by simpa [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] using sym
  let U:Mat:=herm.eigenvectorUnitary
  have adj:star U=U.transpose:=by rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have unit:U*star U=1:=unitary.coe_mul_star_self _
  refine ⟨U.transpose,herm.eigenvalues,?_,?_⟩
  · rw [transpose_transpose,←adj];exact unit
  · change U.transpose*B*U.transpose.transpose=_
    rw [transpose_transpose,←adj]
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using herm.star_mul_self_mul_eq_diagonal

/-- Permuting the three principal axes can place a repeated eigenvalue
in the first two slots. This only reorders the rows of the one fixed
orthogonal matrix at the particle. -/
theorem relabel_principal_frame {B Q:Mat} {d:V} (orth:Q.transpose*Q=1)
    (diag:BlockStress.conjugate Q B=Matrix.diagonal d) (e:Equiv.Perm (Fin 3)) :
    let R:=Q.submatrix e id
    R.transpose*R=1 ∧ BlockStress.conjugate R B=Matrix.diagonal (d ∘ e) := by
  intro R
  constructor
  · ext i j
    change (∑ k,Q (e k) i*Q (e k) j)=_
    rw [Equiv.sum_comp e (fun k=>Q k i*Q k j)];exact congrFun (congrFun orth i) j
  · ext i j
    change (BlockStress.conjugate Q B) (e i) (e j)=_
    rw [diag];simp [Matrix.diagonal,e.injective.eq_iff]

/-- The principal frame may be chosen either with simple spectrum or
with the two equal eigenvalues first. This includes triple stretch. -/
theorem principal_multiplicity_frame (B:Mat) (sym:B.transpose=B) :
    (∃ (Q:Mat) (d:V),Q.transpose*Q=1 ∧ BlockStress.conjugate Q B=Matrix.diagonal d ∧ Function.Injective d) ∨
    ∃ (Q:Mat) (d e:ℝ),Q.transpose*Q=1 ∧ BlockStress.conjugate Q B=Matrix.diagonal ![d,d,e] := by
  obtain ⟨Q,d,orth,diag⟩:=cartesian_principal_frame B sym
  by_cases inj:Function.Injective d
  · exact Or.inl ⟨Q,d,orth,diag,inj⟩
  right
  have repeat' : d 0=d 1 ∨ d 0=d 2 ∨ d 1=d 2:=by
    by_contra! no;apply inj;intro i j h;fin_cases i <;> fin_cases j <;> first | rfl | exact (no.1 h).elim | exact (no.2.1 h).elim | exact (no.2.2 h).elim | exact (no.1 h.symm).elim | exact (no.2.1 h.symm).elim | exact (no.2.2 h.symm).elim
  have form (e:Equiv.Perm (Fin 3)) (eq:d (e 0)=d (e 1)) : ∃ (R:Mat) (a b:ℝ),R.transpose*R=1 ∧ BlockStress.conjugate R B=Matrix.diagonal ![a,a,b]:=by
    obtain ⟨o,h⟩:=relabel_principal_frame orth diag e
    refine ⟨_,d (e 0),d (e 2),o,h.trans (congrArg Matrix.diagonal ?_)⟩
    funext i;fin_cases i <;> first | rfl | exact eq.symm
  rcases repeat' with a|b|c
  · exact form (Equiv.refl _) a
  · apply form (Equiv.swap 1 2);simpa (config:={decide:=true}) [Equiv.swap_apply_def] using b
  · apply form (Equiv.swap 0 2);simpa (config:={decide:=true}) [Equiv.swap_apply_def] using c.symm
end
end Ericksen.Variable
