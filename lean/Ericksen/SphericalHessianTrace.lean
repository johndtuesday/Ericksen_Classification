import Ericksen.PhysicalProperPressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The Cartesian second derivative of a scalar, as a bilinear map. -/
def scalarHessian (Q : V → ℝ) (x : V) := fderiv ℝ (fderiv ℝ Q) x

/-- The three Cartesian second partial derivatives sum to the trace of the
Fréchet Hessian. -/
theorem laplacian_hessian (Q : V → ℝ) (x : V) (reg : ContDiffAt ℝ 2 Q x) :
    shearLaplacian Q x=∑ i,scalarHessian Q x (basisVector i) (basisVector i) := by
  have d:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  apply Finset.sum_congr rfl;intro i _
  have dd:=d.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVector i) x)
  simpa [partialD,scalarHessian,ContinuousLinearMap.comp_apply] using DFunLike.congr_fun dd.fderiv (basisVector i)

/-- Trace of a bilinear map in any orthonormal row frame, with no
orientation restriction. -/
theorem bilinear_trace_ruler (H : V →L[ℝ] V →L[ℝ] ℝ) (E : Mat) (ort : E.transpose*E=1) :
    (∑ i,H (E i) (E i))=∑ i,H (basisVector i) (basisVector i) := by
  let M : Mat:=fun i j=>H (basisVector i) (basisVector j)
  have read (u v : V) : H u v=readTensor M u v:=by
    conv_lhs => rw [←basis_sum u,←basis_sum v]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      readTensor,M,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have eq (i : Fin 3) : H (E i) (E i)=BlockStress.conjugate E M i i:=(read _ _).trans (conjugate_reading M E i i).symm
  simp only [eq];exact OrbitPair.trace_orthogonal E M ort

/-- A second derivative along an arbitrary curved coordinate line contains
the Hessian reading and the first derivative evaluated on its acceleration. -/
theorem scalar_curve_second (Q : V → ℝ) (X U : ℝ → V) (a : ℝ) (W : V)
    (reg : ContDiffAt ℝ 2 Q (X a)) (dx : ∀ᶠ s in 𝓝 a,HasDerivAt X (U s) s)
    (du : HasDerivAt U W a) :
    deriv (deriv (fun s=>Q (X s))) a=scalarHessian Q (X a) (U a) (U a)+fderiv ℝ Q (X a) W := by
  let g:=fderiv ℝ Q
  have grad:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have loc:=dx.self_of_nhds.continuousAt.tendsto.eventually (reg.eventually (by norm_num))
  have eq : deriv (fun s=>Q (X s)) =ᶠ[𝓝 a] fun s=>g (X s) (U s):=
    (loc.and dx).mono fun s h=>( (h.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s h.2).deriv
  have d:=((grad.hasFDerivAt.comp_hasDerivAt a dx.self_of_nhds).clm_apply du).deriv
  rw [eq.deriv_eq];exact d

/-- Differentiate the degree-two Euler law against any Cartesian test
direction with the true derivative of the spinning velocity. -/
theorem degree_two_hessian_row (Q : V → ℝ) (Y : Generator 1) (x v : V)
    (reg : ContDiffAt ℝ 2 Q x) (law : ∀ᶠ y in 𝓝 x,fderiv ℝ Q y (Y.field y)=2*Q y) :
    scalarHessian Q x v (Y.field x)=fderiv ℝ Q x v-fderiv ℝ Q x (Y.rotation v) := by
  have eq : (fun y=>fderiv ℝ Q y (Y.field y)) =ᶠ[𝓝 x] fun y=>2*Q y:=law
  have grad:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have left :=grad.hasFDerivAt.clm_apply (similarity_field_derivative Y x)
  have right:=(reg.differentiableAt (by decide)).hasFDerivAt.const_mul (2:ℝ)
  have e:=DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eq)) v
  simp [ContinuousLinearMap.comp_apply,scalarHessian] at e ⊢;linarith
end
end Ericksen.Plane.Dilation
