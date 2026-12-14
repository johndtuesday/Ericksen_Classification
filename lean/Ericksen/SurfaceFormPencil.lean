import Ericksen.ConstantCurvatureSurface

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Coordinate entries of the Cartesian pairing of two surface differentials. -/
def surfacePairMatrix (A D : P→L[ℝ]V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j=>dot (A (basisVector i)) (D (basisVector j))

/-- Coordinate matrix with the two supplied parameter vectors as columns. -/
def surfaceColumns (w : Fin 2→P) : Matrix (Fin 2) (Fin 2) ℝ := fun i j=>w j i

/-- The two fundamental forms have the indicated unordered characteristic
roots. The sign uses minus the derivative of the chosen normal. -/
def SurfaceFormRoots (D E : P→L[ℝ]V) (k : Fin 2→ℝ) : Prop :=
  ∀ r : ℝ,(surfacePairMatrix (-E) D-r • surfacePairMatrix D D).det=
    (surfacePairMatrix D D).det*(k 0-r)*(k 1-r)

/-- Expand an arbitrary tangent parameter on the two coordinate vectors. -/
theorem surface_parameter_sum (v : P) : (∑ i,v i • basisVector i)=v := by
  ext j;fin_cases j <;> simp [Fin.sum_univ_two,basisVector]

/-- The matrix pairing recovers the Cartesian measurement for every pair
of tangent parameters, without requiring an orthonormal parametrization. -/
theorem surface_pair_evaluate (A D : P→L[ℝ]V) (v w : P) :
    dot (A v) (D w)=dotProduct v ((surfacePairMatrix A D).mulVec w) := by
  conv_lhs => rw [←surface_parameter_sum v,←surface_parameter_sum w]
  simp only [Fin.sum_univ_two,map_add,map_smul]
  change dotProduct (_+_) (_+_)=_
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  simp [surfacePairMatrix,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- Both surface pairings transform by congruence under any choice of two
parameter columns, including a singular choice. -/
theorem surface_pair_congruence (A D : P→L[ℝ]V) (w : Fin 2→P) :
    (surfaceColumns w).transpose*surfacePairMatrix A D*surfaceColumns w=
      fun i j=>dot (A (w i)) (D (w j)) := by
  ext i j
  rw [surface_pair_evaluate]
  simp [surfaceColumns,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- The characteristic determinant in any parameter columns acquires
the square of their determinant. Both scalar factors on the right are
invariant after division by the transformed metric determinant. -/
theorem surface_pencil_congruence (g b W : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    (W.transpose*b*W-r • (W.transpose*g*W)).det=W.det^2*(b-r • g).det := by
  rw [show W.transpose*b*W-r • (W.transpose*g*W)=W.transpose*(b-r • g)*W by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]]
  rw [det_mul,det_mul,det_transpose];ring

/-- A left kernel vector of a root pencil satisfies the eigenvalue pairing
against every physical tangent, even for a multiple root. -/
theorem surface_pencil_kernel {D E : P→L[ℝ]V} {k : Fin 2→ℝ} (h : SurfaceFormRoots D E k) :
    ∃ v : P,v≠0 ∧ ∀ w : P,dot ((-E) v) (D w)=k 0*dot (D v) (D w) := by
  let g:=surfacePairMatrix D D
  let b:=surfacePairMatrix (-E) D
  have zero : (b-k 0 • g).det=0 := by simp [g,b,h (k 0)]
  let M:=b-k 0 • g
  have singular : ¬ Function.Injective M.vecMul := fun inj=>
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_injective_iff_isUnit.mp inj))) zero
  obtain ⟨u,t,eq,ne⟩:=Function.not_injective_iff.mp singular
  let v:=u-t
  have hv : v≠0 := sub_ne_zero.mpr ne
  have ker : v ᵥ* M=0 := by rw [show v=u-t from rfl,sub_vecMul,eq,sub_self]
  refine ⟨v,hv,fun w=>?_⟩
  rw [surface_pair_evaluate,surface_pair_evaluate D]
  have read:=congrArg (fun t : P=>dotProduct t w) ker
  change dotProduct (v ᵥ* (b-k 0 • g)) w=dotProduct 0 w at read
  rw [dotProduct_mulVec,dotProduct_mulVec]
  change dotProduct (v ᵥ* b) w=k 0*dotProduct (v ᵥ* g) w
  have scale : v ᵥ* (k 0 • g)=k 0 • (v ᵥ* g) := by
    ext j;simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two];ring
  simpa only [vecMul_sub,scale,vecMul_smul,sub_dotProduct,smul_dotProduct,zero_dotProduct,
    smul_eq_mul,sub_eq_zero] using read

end
end Ericksen.Variable
