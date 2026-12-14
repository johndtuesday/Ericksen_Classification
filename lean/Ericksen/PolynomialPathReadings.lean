import Ericksen.UnitPathPrimitive
import Mathlib.Analysis.Analytic.Polynomial
namespace Ericksen.OneTwist
open Set Filter Topology MvPolynomial
noncomputable section
variable {κ : Type*}

/-- Evaluate a real polynomial in the actual paths shifted by their base
values. This uses the pointwise algebra structure of the path space. -/
def netPathPolynomial (P : MvPolynomial κ ℝ) (a : κ → ℝ) (v : κ → NetPath) : NetPath :=
  aeval (fun k=>ContinuousMap.const _ (a k)+v k) P

/-- Evaluation at any segment time commutes with polynomial evaluation. -/
theorem net_path_polynomial_apply (P : MvPolynomial κ ℝ) (a : κ → ℝ) (v : κ → NetPath) (t : unitInterval) :
    netPathPolynomial P a v t=eval (fun k=>a k+v k t) P :=
  MvPolynomial.comp_aeval_apply (fun k=>ContinuousMap.const _ (a k)+v k) (ContinuousMap.evalAlgHom ℝ ℝ t) P

/-- Polynomial evaluation on Banach-space paths, followed by the bounded
primitive, depends analytically on all input paths. -/
theorem net_path_polynomial_analytic [Fintype κ] (P : κ → MvPolynomial κ ℝ) (a : κ → ℝ) :
    AnalyticAt ℝ (fun v : κ → NetPath=>fun k=>netPrimitive (netPathPolynomial (P k) a v)) 0 := by
  apply analyticAt_pi_iff.mpr
  intro k
  apply netPrimitive.analyticAt _ |>.comp
  exact AnalyticAt.aeval_mvPolynomial (fun j=>
    analyticAt_const.add ((ContinuousLinearMap.proj j : (κ→NetPath) →L[ℝ] NetPath).analyticAt 0)) (P k)
end
end Ericksen.OneTwist
