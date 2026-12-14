import Ericksen.DirectorFrameReadings
import Ericksen.NormalShapeColumns
import Ericksen.FlatPlacementConnections

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- Cartesian synthesis matrix whose columns are the three moving vectors. -/
def movingFrameMatrix (E : Fin 3 → V → V) (y : V) : Mat := Matrix.of fun i j => E j y i

/-- The linear map taking frame components to a Cartesian vector. -/
def frameSynthesis (E : Fin 3 → V → V) (y : V) : V →L[ℝ] V := linear (movingFrameMatrix E y)

/-- The covector extracting the indicated component in the moving frame. -/
def frameDual (E : Fin 3 → V → V) (i : Fin 3) (y : V) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (frameSynthesis E y).inverse

/-- Synthesis is the linear combination of the actual frame columns. -/
theorem frame_synthesis_sum (E : Fin 3 → V → V) (y v : V) :
    frameSynthesis E y v=∑ i,v i • E i y := by
  ext j;simp [frameSynthesis,linear_apply,movingFrameMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

/-- A nonzero Cartesian determinant makes the synthesis operator invertible. -/
theorem frame_synthesis_invertible {E : Fin 3 → V → V} {y : V} (live : (movingFrameMatrix E y).det≠0) :
    (frameSynthesis E y).IsInvertible := by
  apply Ericksen.Repeated.normal_immersion_invertible
  simpa only [frameSynthesis,linear_apply,Function.Injective] using
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr live.isUnit)

/-- On a basis vector the synthesis map returns the corresponding column. -/
theorem frame_synthesis_column (E : Fin 3 → V → V) (y : V) (i : Fin 3) :
    frameSynthesis E y (basisVector i)=E i y := by simp [frame_synthesis_sum,basisVector,ite_smul]

/-- Dual evaluations on the original columns are the Kronecker readings. -/
theorem frame_dual_reading {E : Fin 3 → V → V} {y : V} (live : (movingFrameMatrix E y).det≠0) (i j : Fin 3) :
    frameDual E i y (E j y)=basisVector j i := by
  exact congrFun ((frame_synthesis_invertible live).inverse_apply_eq.mpr (frame_synthesis_column E y j).symm) i

/-- Every Cartesian vector is the sum of its frame components times the columns. -/
theorem frame_dual_expansion {E : Fin 3 → V → V} {y : V} (live : (movingFrameMatrix E y).det≠0) (v : V) :
    (∑ i,frameDual E i y v • E i y)=v := by
  rw [show (∑ i,frameDual E i y v • E i y)=frameSynthesis E y ((frameSynthesis E y).inverse v) from
    (frame_synthesis_sum E y _).symm]
  exact ((frame_synthesis_invertible live).inverse_apply_eq.mp rfl).symm

/-- Synthesis has the same regularity at the mark as the given columns. -/
theorem frame_synthesis_regular {n : WithTop ℕ∞} {E : Fin 3 → V → V} {z : V}
    (sm : ∀ i,ContDiffAt ℝ n (E i) z) : ContDiffAt ℝ n (frameSynthesis E) z := by
  let S (y : V) := ∑ i:Fin 3,(ContinuousLinearMap.smulRightL ℝ V V (ContinuousLinearMap.proj i)) (E i y)
  have smooth : ContDiffAt ℝ n S z := ContDiffAt.sum fun i _=>
    (ContinuousLinearMap.smulRightL ℝ V V (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp z (sm i)
  have eq : S=frameSynthesis E := by
    funext y;ext1 v;simp only [S,ContinuousLinearMap.sum_apply,frame_synthesis_sum];rfl
  exact eq ▸ smooth

/-- Nondegeneracy persists on a neighborhood with no chosen orientation. -/
theorem frame_nonsingular_near {E : Fin 3 → V → V} {z : V} (sm : ∀ i,ContinuousAt (E i) z)
    (live : (movingFrameMatrix E z).det≠0) : ∀ᶠ y in 𝓝 z,(movingFrameMatrix E y).det≠0 := by
  have h : ContinuousAt (movingFrameMatrix E) z := continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>
    (continuous_apply i).continuousAt.comp (sm j)
  exact (continuous_id.matrix_det.continuousAt.comp h).eventually_ne live

/-- Dual component readings are smooth at each regular mark to the order of the columns. -/
theorem frame_dual_regular {n : WithTop ℕ∞} {E : Fin 3 → V → V} {z : V}
    (sm : ∀ i,ContDiffAt ℝ n (E i) z) (live : (movingFrameMatrix E z).det≠0) (i : Fin 3) :
    ContDiffAt ℝ n (frameDual E i) z :=
  contDiffAt_const.clm_comp ((frame_synthesis_invertible live).contDiffAt_map_inverse.comp z (frame_synthesis_regular sm))

end
end Ericksen.Variable
