import Ericksen.Statement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix

namespace Cartesian
def jac (f : V → V) (q : V) : Mat := fun i j => fderiv ℝ f q (basisVector j) i

theorem basis_sum (v : V) : ∑ j : Fin 3, v j • basisVector j = v := by
  funext i
  simp [Finset.sum_apply, basisVector, smul_eq_mul]

theorem mat_action (f : V → V) (q v : V) :
    (jac f q).mulVec v = fderiv ℝ f q v := by
  conv_rhs => rw [← basis_sum v]
  funext i
  simp [jac, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm]

theorem jac_comp (f g : V → V) (q : V) (hf : DifferentiableAt ℝ f (g q))
    (hg : DifferentiableAt ℝ g q) : jac (f ∘ g) q = jac f (g q) * jac g q := by
  ext i j
  change fderiv ℝ (f ∘ g) q (basisVector j) i =
    (jac f (g q)).mulVec (fderiv ℝ g q (basisVector j)) i
  rw [mat_action, fderiv_comp q hf hg]
  rfl


def linear (M : Mat) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => ∑ j, M i j • (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

theorem linear_apply (M : Mat) (v : V) : linear M v = M.mulVec v := by
  ext i
  simp [linear, Matrix.mulVec, dotProduct, ContinuousLinearMap.sum_apply]

theorem jac_linear (M : Mat) (x : V) : jac M.mulVec x = M := by
  ext i j
  change fderiv ℝ (fun v => M.mulVec v) x (basisVector j) i = _
  simp only [← linear_apply, (linear M).hasFDerivAt.fderiv]
  simp [linear_apply, Matrix.mulVec, dotProduct, basisVector]

end Cartesian
open Cartesian

namespace Motion

def undo (h : Motion) (y : V) := h.Q.transpose.mulVec (y - h.offset)
theorem act_undo (h : Motion) (y : V) : h.act (h.undo y) = y := by
  simp [Motion.act, undo, mulVec_mulVec, mul_eq_one_comm.mpr h.orthogonal]
theorem undo_act (h : Motion) (y : V) : h.undo (h.act y) = y := by
  simp [Motion.act, undo, mulVec_mulVec, h.orthogonal]
theorem act_deriv (h : Motion) (y : V) : HasFDerivAt h.act (linear h.Q) y := by
  simpa only [Motion.act, ← linear_apply] using ((linear h.Q).hasFDerivAt (x := y)).add_const h.offset
theorem undo_deriv (h : Motion) (y : V) : HasFDerivAt h.undo (linear h.Q.transpose) y := by
  simpa only [undo, ← linear_apply, ContinuousLinearMap.comp_id] using
    ((linear h.Q.transpose).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const h.offset))
theorem jac_act (h : Motion) (y : V) : jac h.act y = h.Q := by
  ext i j
  simp [jac, (act_deriv h y).fderiv, linear_apply, mulVec, dotProduct, basisVector]
theorem jac_undo (h : Motion) (y : V) : jac h.undo y = h.Q.transpose := by
  ext i j
  simp [jac, (undo_deriv h y).fderiv, linear_apply, mulVec, dotProduct, basisVector]

theorem map_act (h : Motion) (x : V) : map h.act (𝓝 x) = 𝓝 (h.act x) := by
  apply le_antisymm (h.act_deriv x).continuousAt
  calc
    𝓝 (h.act x) = map (h.act ∘ h.undo) (𝓝 (h.act x)) := by simp [Function.comp_def, act_undo]
    _ = map h.act (map h.undo (𝓝 (h.act x))) := map_map.symm
    _ ≤ map h.act (𝓝 x) := Filter.map_mono (by simpa [undo_act] using (h.undo_deriv (h.act x)).continuousAt.tendsto)

end Motion
end
end Ericksen.Local
