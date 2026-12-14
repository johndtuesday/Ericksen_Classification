import Ericksen.SurfaceFormPencil
import Ericksen.SurfaceMetricBasis

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The measured first fundamental form becomes the identity in a pair
of orthonormal physical tangents. In particular the parameter change
and the original first fundamental form are nonsingular. -/
theorem surface_metric_congruence {D : P→L[ℝ]V} {w : Fin 2→P}
    (h : ∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0) :
    let W:=surfaceColumns w
    W.transpose*surfacePairMatrix D D*W=1 ∧ W.det^2*(surfacePairMatrix D D).det=1 := by
  intro W
  have idm : W.transpose*surfacePairMatrix D D*W=1 := by
    rw [surface_pair_congruence D D w]
    ext i j;simpa [Matrix.one_apply] using h i j
  refine ⟨idm,?_⟩
  have t:=congrArg Matrix.det idm
  rw [det_mul,det_mul,det_transpose,det_one] at t
  linarith only [show W.det^2*(surfacePairMatrix D D).det=W.det*(surfacePairMatrix D D).det*W.det by ring,t]

/-- In an orthonormal parameter basis the determinant of the measured
shape pencil is monic and has exactly the given two linear factors. -/
theorem surface_orthonormal_polynomial {D E : P→L[ℝ]V} {k : Fin 2→ℝ} (spec : SurfaceFormRoots D E k)
    {w : Fin 2→P} (unit : ∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0) (r : ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j=>dot ((-E) (w i)) (D (w j))
    (B-r • 1).det=(k 0-r)*(k 1-r) := by
  intro B
  let W:=surfaceColumns w
  have h:=surface_pencil_congruence (surfacePairMatrix D D) (surfacePairMatrix (-E) D) W r
  obtain ⟨g,d⟩:=surface_metric_congruence unit
  change (W.transpose*surfacePairMatrix (-E) D*W-r • (W.transpose*surfacePairMatrix D D*W)).det=_ at h
  rw [g,surface_pair_congruence (-E) D w,spec r] at h
  exact h.trans (by linear_combination (k 0-r)*(k 1-r)*d)

/-- If one unit vector is a root direction for the symmetric pencil,
the other unit vector has the second root. The evaluation point k₀+1
makes the argument valid when the two roots coincide. -/
theorem surface_diagonal_pencil {B : Matrix (Fin 2) (Fin 2) ℝ} {k : Fin 2→ℝ}
    (sym : B.transpose=B) (a : B 0 0=k 0) (off : B 0 1=0)
    (poly : ∀ r : ℝ,(B-r • 1).det=(k 0-r)*(k 1-r)) : B=diagonal k := by
  have s : B 1 0=0:=(congrFun (congrFun sym 0) 1).trans off
  have q:=poly (k 0+1)
  simp [Matrix.det_fin_two,Matrix.one_apply,a,off,s] at q
  have last : B 1 1=k 1 := by linarith
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,a,off,s,last]

/-- Simultaneous diagonalization of the two fundamental forms at a mark.
It uses only immersion rank, symmetry of the measured second form, and
the determinant identity. No preselected eigenvectors occur. -/
theorem surface_pencil_diagonalize {D E : P→L[ℝ]V} {k : Fin 2→ℝ} (rank : Function.Injective D)
    (sym : (surfacePairMatrix (-E) D).transpose=surfacePairMatrix (-E) D) (spec : SurfaceFormRoots D E k) :
    ∃ w : Fin 2→P,(∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0) ∧
      ∀ i j,dot ((-E) (w i)) (D (w j))=(diagonal k) i j := by
  obtain ⟨v,nz,ker⟩:=surface_pencil_kernel spec
  obtain ⟨w,c,_,first,unit⟩:=surface_adapted_tangents D rank nz
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j=>dot ((-E) (w i)) (D (w j))
  have bs : B.transpose=B := by
    have h:=surface_pair_congruence (-E) D w
    change _=B at h
    rw [←h,transpose_mul,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  have firstRow (j : Fin 2) : B 0 j=k 0*(if (0 : Fin 2)=j then 1 else 0) := by
    rw [←unit 0 j]
    change dot ((-E) (w 0)) (D (w j))=_
    conv_lhs => arg 1;rw [first,map_smul]
    conv_rhs => arg 2;arg 1;rw [first,map_smul]
    change dotProduct (_ • _) _=k 0*dotProduct (_ • _) _
    simp only [smul_dotProduct,smul_eq_mul];rw [show dotProduct ((-E) v) (D (w j))=_ from ker _];change c*(k 0*dot (D v) (D (w j)))=k 0*(c*dot (D v) (D (w j)));ring
  have diag:=surface_diagonal_pencil bs (by simpa using firstRow 0) (by simpa using firstRow 1)
    (surface_orthonormal_polynomial spec unit)
  exact ⟨w,unit,fun i j=>congrFun (congrFun diag i) j⟩

end
end Ericksen.Variable
