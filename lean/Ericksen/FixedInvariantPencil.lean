import Ericksen.CartesianPrincipalFrames
import Ericksen.FiniteSpectralRoots
import Ericksen.PhysicalInvariantDifferentials

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- In three Cartesian dimensions the two strain invariants and the
determinant fix the entire shifted determinant, including multiplicities. -/
theorem strain_pencil_of_trace_pair (B : Mat) (r : ℝ) :
    (B-r • (1:Mat)).det=B.det-r*tracePair B 1+r^2*tracePair B 0-r^3 := by
  simp [Matrix.det_fin_three,tracePair,tr,Fin.sum_univ_three,Matrix.adjugate_fin_three,Matrix.one_apply]
  ring

/-- Identical real three-factor pencils have the very same three entries
up to permutation. The cancellation is performed away from the selected
root, so the assertion also distinguishes a double from a triple root. -/
theorem relabel_three_roots {d e : V}
    (eq : ∀ r : ℝ,(∏ i,(d i-r))=∏ i,(e i-r)) :
    ∃ p : Equiv.Perm (Fin 3),e ∘ p=d := by
  have zero : (∏ i,(e i-d 0))=0 := (eq _).symm.trans (Finset.prod_eq_zero (f:=fun i=>d i-d 0) (Finset.mem_univ 0) (sub_self _))
  obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp zero
  let p : Equiv.Perm (Fin 3):=Equiv.swap 0 j
  let f := e ∘ p
  have first : f 0=d 0 := by simpa [f,p] using sub_eq_zero.mp hj
  have tail (r : ℝ) (nr : d 0≠r) : (d 1-r)*(d 2-r)=(f 1-r)*(f 2-r) := by
    have perm : (∏ i,(f i-r))=∏ i,(e i-r) := Equiv.prod_comp p (fun i=>e i-r)
    have h:=(eq r).trans perm.symm
    simp only [Fin.prod_univ_three,first,mul_assoc] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr nr) h
  have plus := tail (d 0+1) (by linarith)
  have minus := tail (d 0-1) (by linarith)
  have sum : d 1+d 2=f 1+f 2 := by linear_combination (minus-plus)/2
  have prod : d 1*d 2=f 1*f 2 := by linear_combination plus+(d 0+1)*sum
  have root : (f 1-d 1)*(f 1-d 2)=0 := by linear_combination prod-(f 1)*sum
  rcases mul_eq_zero.mp root with a|b
  · refine ⟨p,?_⟩
    change f=d
    funext i;fin_cases i
    · exact first
    · exact sub_eq_zero.mp a
    · change f 2=d 2; linarith only [sum,a]
  · refine ⟨(Equiv.swap 1 2).trans p,?_⟩
    change f ∘ (Equiv.swap 1 2)=d
    funext i;fin_cases i <;> simp (config:={decide:=true}) [Function.comp_def,Equiv.swap_apply_def] <;> first | exact first | linarith

/-- A diagonal reading in an orthonormal frame gives the inverse
orthogonal conjugation used by the physical fixed-spectrum predicate. -/
theorem undo_principal_frame {B Q : Mat} {d : V} (orth : Q.transpose*Q=1)
    (eq : BlockStress.conjugate Q B=diagonal d) :
    Q.transpose.transpose*Q.transpose=1 ∧ B=BlockStress.conjugate Q.transpose (diagonal d) := by
  constructor
  · simpa using mul_eq_one_comm.mp orth
  · rw [←eq];simp [BlockStress.conjugate,←Matrix.mul_assoc,orth,Matrix.mul_assoc Q.transpose B]
    rw [Matrix.mul_assoc,orth,mul_one]

/-- Every physical strain with the same two invariant readings and
determinant as one marked diagonalization belongs to its orthogonal orbit.
The neighboring principal bases need no regular dependence on position. -/
theorem fixed_invariant_spectral_orbit {B C Q : Mat} {d : V} (sym : C.transpose=C)
    (orth : Q.transpose*Q=1) (base : BlockStress.conjugate Q B=diagonal d)
    (pair : tracePair C=tracePair B) (vol : C.det=B.det) :
    ∃ U : Mat,U.transpose*U=1 ∧ C=BlockStress.conjugate U (diagonal d) := by
  obtain ⟨R,e,hr,he⟩:=cartesian_principal_frame C sym
  have b:=undo_principal_frame orth base
  have c:=undo_principal_frame hr he
  obtain ⟨p,ep⟩:=relabel_three_roots (d:=d) (e:=e) (fun r=>calc
    _=(B-r • (1:Mat)).det := by rw [b.2,frame_pencil_det _ _ b.1]
    _=(C-r • (1:Mat)).det := by rw [strain_pencil_of_trace_pair,strain_pencil_of_trace_pair C,pair,vol]
    _=_ := by rw [c.2,frame_pencil_det _ _ c.1])
  obtain ⟨o,h⟩:=relabel_principal_frame hr he p
  rw [ep] at h
  exact ⟨_,undo_principal_frame o h⟩

end
end Ericksen.Variable
