import Ericksen.OrthonormalSurfacePencil
import Ericksen.SurfaceNormalJets

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Principal values read from a diagonalized second form give vector
Weingarten equations, because the defect also has zero normal component. -/
theorem surface_weingarten_from_pairings {D E : P→L[ℝ]V} {n : V} {w : Fin 2→P} {k : Fin 2→ℝ}
    (nn : dot n n=1) (normal : ∀ t,dot n (D t)=0) (tangentRate : ∀ t,dot (E t) n=0)
    (unit : ∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0)
    (values : ∀ i j,dot ((-E) (w i)) (D (w j))=Matrix.diagonal k i j) :
    ∀ i,E (w i)=(-k i) • D (w i) := by
  have gr:=surface_complete_frame nn normal unit
  intro i
  apply sub_eq_zero.mp
  apply (basis_tests gr (fun _=>one_ne_zero)).2
  have spatial (j : Fin 2) : dotProduct (E (w i)-(-k i) • D (w i)) (D (w j))=0 := by
    have h:=values i j
    change dotProduct (-(E (w i))) (D (w j))=_ at h
    rw [neg_dotProduct] at h
    rw [sub_dotProduct,smul_dotProduct,show dotProduct (D (w i)) (D (w j))=_ from unit i j]
    by_cases h' : i=j
    · subst j;simpa [Matrix.diagonal] using (show dotProduct (E (w i)) (D (w i))+k i=0 by
        rw [Matrix.diagonal_apply_eq] at h;linarith)
    · simp [Matrix.diagonal,h'] at h; simp [h',h]
  intro j;fin_cases j
  · exact spatial 0
  · exact spatial 1
  · change dotProduct (E (w i)-(-k i) • D (w i)) n=0
    rw [sub_dotProduct,smul_dotProduct,show dotProduct (E (w i)) n=0 from tangentRate _,
      show dotProduct (D (w i)) n=0 from (dotProduct_comm ..).trans (normal _),smul_zero,sub_zero]

/-- The pointwise conclusion of Appendix A.1 from the first and second
fundamental forms at a regular mark. Position is C², the chosen normal
is differentiable there, and unit normality and orthogonality hold near it. -/
theorem curvature_reading_of_forms {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (sx : ContDiffAt ℝ 2 X z) (sn : DifferentiableAt ℝ N z) (rank : Function.Injective (fderiv ℝ X z))
    (normal : ∀ᶠ y in 𝓝 z,dot (N y) (N y)=1 ∧ ∀ t,dot (N y) (fderiv ℝ X y t)=0)
    (h : SurfaceFormRoots (fderiv ℝ X z) (fderiv ℝ N z) k) : SurfaceCurvatureReading X N k z := by
  let D:=fderiv ℝ X z
  let E:=fderiv ℝ N z
  have sym : (surfacePairMatrix (-E) D).transpose=surfacePairMatrix (-E) D := by
    ext i j;change dotProduct (-(E (basisVector j))) (D (basisVector i))=dotProduct (-(E (basisVector i))) (D (basisVector j))
    rw [neg_dotProduct,neg_dotProduct]
    exact surface_normal_form_symmetric sx sn (normal.mono fun _ a=>a.2) j i
  obtain ⟨w,unit,val⟩:=surface_pencil_diagonalize rank sym h
  obtain ⟨nn,orth⟩:=normal.self_of_nhds
  exact ⟨w,surface_complete_frame nn orth unit,surface_weingarten_from_pairings nn orth
    (surface_unit_normal_rate sn (normal.mono fun _ a=>a.1)) unit val⟩

/-- Pointwise orthonormal principal readings imply the full characteristic
polynomial in the original coordinates, for every scalar argument. -/
theorem surface_roots_of_reading {X N : P→V} {k : Fin 2→ℝ} {z : P} (read : SurfaceCurvatureReading X N k z) :
    SurfaceFormRoots (fderiv ℝ X z) (fderiv ℝ N z) k := by
  obtain ⟨w,gr,shape⟩:=read
  let D:=fderiv ℝ X z;let E:=fderiv ℝ N z;let W:=surfaceColumns w
  have unit (i j : Fin 2) : dot (D (w i)) (D (w j))=if i=j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> first | exact gr 0 0 | exact gr 0 1 | exact gr 1 0 | exact gr 1 1
  obtain ⟨met,scale⟩:=surface_metric_congruence unit
  have dg : W.transpose*surfacePairMatrix (-E) D*W=Matrix.diagonal k := by
    rw [surface_pair_congruence (-E) D w]
    ext i j;change dotProduct (-(E (w i))) (D (w j))=_
    rw [show E (w i)=(-k i) • D (w i) from shape i,neg_smul,neg_neg,smul_dotProduct,
      show dotProduct (D (w i)) (D (w j))=_ from unit i j]
    by_cases h : i=j <;> simp [h,Matrix.diagonal]
  intro r
  have h:=surface_pencil_congruence (surfacePairMatrix D D) (surfacePairMatrix (-E) D) W r
  rw [dg,met] at h
  have poly : (Matrix.diagonal k-r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det=(k 0-r)*(k 1-r) := by
    simp [det_fin_two,Matrix.diagonal,Matrix.one_apply]
  rw [poly] at h
  have nz : W.det^2≠0 := by intro eq; change W.det^2*_=1 at scale;rw [eq,zero_mul] at scale;exact zero_ne_one scale
  apply mul_left_cancel₀ nz
  change _=W.det^2*((surfacePairMatrix D D).det*(k 0-r)*(k 1-r))
  rw [←h]
  linear_combination -(k 0-r)*(k 1-r)*scale

/-- The characteristic polynomial and the principal-vector formulation
of curvature are equivalent under the local Euclidean surface hypotheses. -/
theorem surface_forms_iff_reading {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (sx : ContDiffAt ℝ 2 X z) (sn : DifferentiableAt ℝ N z) (rank : Function.Injective (fderiv ℝ X z))
    (normal : ∀ᶠ y in 𝓝 z,dot (N y) (N y)=1 ∧ ∀ t,dot (N y) (fderiv ℝ X y t)=0) :
    SurfaceFormRoots (fderiv ℝ X z) (fderiv ℝ N z) k ↔ SurfaceCurvatureReading X N k z :=
  ⟨curvature_reading_of_forms sx sn rank normal,surface_roots_of_reading⟩

end
end Ericksen.Variable
