import Ericksen.VaryingTilt
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

def axisMatrix (θ : V → ℝ) (x : V) : Mat := fun i j => axes θ j x i

theorem axisMatrix_unit (θ : V → ℝ) (x : V) : (axisMatrix θ x).transpose*axisMatrix θ x=1 := by
  ext i j; change (∑ a,axes θ i x a*axes θ j x a)=_
  rw [axes_orthonormal θ x i j]; rfl

def measuredBlock (C : V → Mat) (θ : V → ℝ) (x : V) :=
  (axisMatrix θ x).transpose*C x*axisMatrix θ x

/-- The metric normal form in the actual rotating frame follows from its
measured axial column and symmetry, without a spectral assumption. -/
theorem measured_normal_form (C : V → Mat) (θ τ : V → ℝ) (k : ℝ) {x : V}
    (sym : (C x).transpose=C x) (column : (C x).mulVec (axial x)=k • axialFormField θ τ x) :
    let T := measuredBlock C θ x
    T=borderedMetric (T 0 0) (T 0 1) (T 1 1) (k*τ x) k := by
  let R := axisMatrix θ x; let T := measuredBlock C θ x
  have ts : T.transpose=T := by simp [T,measuredBlock,transpose_mul,sym,Matrix.mul_assoc]
  have col : (fun i => T i 2)=R.transpose.mulVec ((C x).mulVec (axial x)) := by
    rw [mulVec_mulVec]; funext i
    change (∑ j,(R.transpose*C x) i j*R j 2)=_
    rfl
  have pair (i : Fin 3) : T i 2=k*(dot (axes θ i x) (axial x)+τ x*dot (axes θ i x) (normal θ x)) := by
    have eq := congrFun col i; rw [column,mulVec_smul] at eq
    change T i 2=k*dotProduct (axes θ i x) (axial x+τ x • normal θ x) at eq
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using eq
  have G (i j : Fin 3) : dot (axes θ i x) (axes θ j x)=if i=j then 1 else 0 := axes_orthonormal θ x i j
  have p (i : Fin 3) : T i 2=k*((if i=(2:Fin 3) then 1 else 0)+τ x*(if i=(0:Fin 3) then 1 else 0)) := by
    rw [← G i 2,← G i 0]; exact pair i
  have a02 : T 0 2=k*τ x := by simpa using p 0
  have a12 : T 1 2=0 := by simpa using p 1
  have a22 : T 2 2=k := by simpa using p 2
  have swap (i j) : T j i=T i j := congrFun (congrFun ts i) j
  dsimp only; change T=_
  ext i j; fin_cases i <;> fin_cases j
  all_goals first | rfl | exact a02 | exact a12 | exact a22 | exact swap _ _ | exact (swap _ _).trans a02 | exact (swap _ _).trans a12

/-- Measured, fixed-volume, fixed-spectrum material entries obey the three
spectral profile identities pointwise on the nonprincipal branch. -/
theorem measured_spectral_entries (C : V → Mat) (θ τ : V → ℝ) (k L B : ℝ) {x : V} (hk : k≠0)
    (nz : τ x≠0) (sym : (C x).transpose=C x) (column : (C x).mulVec (axial x)=k • axialFormField θ τ x)
    (vol : (C x).det=1) (pair : tracePair (C x)=![L,B]) :
    let T := measuredBlock C θ x; let A := T 0 0-k*(τ x)^2
    let E := L-k; let c := B-k⁻¹-k*E
    T 1 1=k+c/(k*(τ x)^2) ∧ A=E-k*(τ x)^2-T 1 1 ∧ (T 0 1)^2=A*T 1 1-k⁻¹ := by
  let R := axisMatrix θ x; let T := measuredBlock C θ x
  let A := T 0 0-k*(τ x)^2
  have ru := axisMatrix_unit θ x
  have qr : R*R.transpose=1 := mul_eq_one_comm.mp ru
  have shape : T=borderedMetric (A+k*(τ x)^2) (T 0 1) (T 1 1) (k*τ x) k := by
    simpa only [A,sub_add_cancel] using measured_normal_form C θ τ k sym column
  have tr : tracePair T=![L,B] := (BlockStress.pair_conj R.transpose (C x) (by simpa using qr)).trans pair
  have vt : T.det=1 := by simpa [T,measuredBlock,det_mul,vol,R] using BlockStress.det_square R ru
  rw [shape] at tr vt
  exact reconstruct_entries hk nz vt (congrFun tr 0) (congrFun tr 1)

/-- In a Cartesian chart with axial source translation, the shear of the
actual placement determines its entire material Gram column. -/
theorem physical_axial_column (c : Chart) (v : V) {x : V} (hx : x∈c.source)
    (push : fderiv ℝ (placed c) x (axial x)=v) :
    (pullMetric (placed c) x).mulVec (axial x)=
      (fun i => partialD i (translationShear (placed c) (basisVector 2) v) x)+dot v v • axial x := by
  funext i
  have df := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have e := shear_gradient_flux (placed c) df (basisVector 2) v push i
  have one : dot (basisVector (2:Fin 3)) (basisVector 2)=1 := by simp [dot,basisVector]
  have coord : axisForm (basisVector (2:Fin 3)) (basisVector i)=axial x i := by simp [axisForm_apply,axial,dot,basisVector]
  simp only [one,div_one,coord,killingFlux,constantTranslation_field] at e
  change (pullMetric (placed c) x).mulVec (basisVector 2) i=_+dot v v*axial x i
  linarith

end
end Ericksen.Tilt
