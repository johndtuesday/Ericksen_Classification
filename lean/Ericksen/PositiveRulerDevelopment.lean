import Ericksen.ParallelMetricDevelopment
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- The Gram matrix of a ruler at a point, read in the Cartesian basis. -/
def rulerGram (g : V→L[ℝ](V→L[ℝ]ℝ)) : Mat :=
  Matrix.of fun i j=>g (basisVector i) (basisVector j)

/-- A positive-definite Cartesian ruler has an orthonormal basis. The
construction takes the inverse of the positive square root of its Gram matrix. -/
theorem positive_ruler_basis (g : V→L[ℝ](V→L[ℝ]ℝ)) (pos : (rulerGram g).PosDef) :
    ∃ b : Fin 3→V,(Matrix.of (fun i j=>b j i) : Mat).det≠0 ∧
      ∀ i j,g (b i) (b j)=dot (basisVector i) (basisVector j) := by
  let C:=pos.posSemidef.sqrt
  have sq : C*C=rulerGram g:=pos.posSemidef.sqrt_mul_self
  have sym : C.transpose=C:=by simpa only [←Matrix.conjTranspose_eq_transpose_of_trivial] using pos.posSemidef.posSemidef_sqrt.1.eq
  have live : C.det≠0:=by
    have h:=congrArg Matrix.det sq
    rw [Matrix.det_mul] at h
    intro bad;rw [bad,zero_mul] at h;exact pos.det_pos.ne h
  have dc (i : Fin 3) (k : Fin 3) : linear C (basisVector i) k=C k i := by
    simp [linear_apply,Matrix.mulVec,dotProduct,basisVector]
  let E : Fin 3→V→V:=fun i _=>basisVector i
  have unit : (movingFrameMatrix E 0).det≠0:=by
    rw [show movingFrameMatrix E 0=1 by ext i j;simp [movingFrameMatrix,E,basisVector,Matrix.one_apply,eq_comm]];simp
  have metric : g=developedRuler (linear C):=frame_reading_ext unit fun i=>frame_reading_ext unit fun j=>by
    rw [developed_ruler_apply]
    change rulerGram g i j=∑ k,linear C (basisVector i) k*linear C (basisVector j) k
    simp only [dc,←sq,Matrix.mul_apply];exact Finset.sum_congr rfl fun k _=>congrArg (fun t=>t*C k j) (congrFun (congrFun sym k) i)
  let b (i : Fin 3) : V:=fun k=>C⁻¹ k i
  have mb : (Matrix.of (fun i j=>b j i) : Mat)=C⁻¹:=rfl
  have act (i : Fin 3) : linear C (b i)=basisVector i := by
    ext k
    have h:=congrFun (congrFun (Matrix.mul_nonsing_inv C live.isUnit) k) i
    simpa only [linear_apply,Matrix.mulVec,dotProduct,b,Matrix.mul_apply,basisVector,Matrix.one_apply,eq_comm] using h
  refine ⟨b,mb ▸ ?_,fun i j=>?_⟩
  · rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_ne_zero live
  · rw [metric,developed_ruler_apply,act,act]

/-- Section 6.5: a locally flat smooth torsion-free metric connection
has a centered Euclidean development with smooth inverse on the original germ.
The only positivity check is at the mark. No frame or coordinate ansatz is input. -/
theorem flat_metric_development {A : V→ParallelCoefficient} {g : V→V→L[ℝ](V→L[ℝ]ℝ)} {z : V}
    (s : ContDiffAt ℝ ∞ A z) (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y)
    (tors : ∀ᶠ y in 𝓝 z,∀ u v,A y u v=A y v u)
    (metric : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ g y ∧ parallelMetricAt A g y)
    (pos : (rulerGram (g z)).PosDef) :
    ∃ e : PartialHomeomorph V V,z∈e.source ∧ e z=0 ∧ ContDiffAt ℝ ∞ (e : V→V) z ∧
      ContDiffAt ℝ ∞ (e.symm : V→V) 0 ∧
      ∀ᶠ y in 𝓝 z,∀ u v,g y u v=dot (fderiv ℝ (e : V→V) y u) (fderiv ℝ (e : V→V) y v) := by
  obtain ⟨b,basis,orth⟩:=positive_ruler_basis (g z) pos
  exact develop_from_parallel_basis s flat tors metric basis orth

end
end Ericksen.Variable
