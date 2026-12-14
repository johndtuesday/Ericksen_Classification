import Ericksen.LeafMetricTwoJets

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A fixed affine coordinate change through z. Only the constant value c of
the shift is removed, so the new coordinate directions commute. -/
def frozenLeafMap (z : V) (c : ℝ) (y : V) : V := y-(c*(y 0-z 0)) • basisVector 2

/-- The constant derivative of the frozen affine shear. -/
def frozenLeafLinear (c : ℝ) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V-
  (c • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)).smulRight (basisVector 2)

/-- The affine shear is smooth, fixes the original mark, and has its
stated derivative at every point. -/
theorem frozen_leaf_map_calculus (z : V) (c : ℝ) : frozenLeafMap z c z=z ∧
    ContDiff ℝ ∞ (frozenLeafMap z c) ∧ ∀ y,HasFDerivAt (frozenLeafMap z c) (frozenLeafLinear c) y := by
  have eq : frozenLeafMap z c=fun y => frozenLeafLinear c y+(c*z 0) • basisVector 2 := by
    funext y i
    by_cases hi : i=2 <;> simp [frozenLeafMap,frozenLeafLinear,basisVector,mul_sub,sub_mul,hi] <;> ring
  refine ⟨by simp [frozenLeafMap],?_,?_⟩
  · rw [eq];exact (frozenLeafLinear c).contDiff.add contDiff_const
  · intro y;rw [eq];exact (frozenLeafLinear c).hasFDerivAt.add_const _

/-- The first coordinate derivative after freezing is D=∂ₜ−c∂ᵧ. The
other two remain the original x and y readings. -/
theorem frozen_leaf_partial {f : V → ℝ} (z : V) (c : ℝ) {y : V}
    (df : DifferentiableAt ℝ f (frozenLeafMap z c y)) (i : Fin 3) :
    pd i (f ∘ frozenLeafMap z c) y=pd i f (frozenLeafMap z c y)-
      (if i=0 then c else 0)*pd 2 f (frozenLeafMap z c y) := by
  unfold pd
  rw [(df.hasFDerivAt.comp y ((frozen_leaf_map_calculus z c).2.2 y)).fderiv,ContinuousLinearMap.comp_apply]
  have col : frozenLeafLinear c (basisVector i)=basisVector i-(if i=0 then c else 0) • basisVector 2 := by
    funext j;fin_cases i <;> simp [frozenLeafLinear,basisVector]
  rw [col,map_sub,map_smul];rfl

/-- The frozen first and second partials used by the four curvature rows.
The second index j is transverse. Thus no derivative of a variable shift
enters these Hessian columns. -/
theorem frozen_leaf_jets {f : V → ℝ} {z : V} (c : ℝ) (sf : ContDiffAt ℝ 2 f z) :
    let g:=leafJet (f ∘ frozenLeafMap z c) z
    (∀ i,g.grad i=pd i f z-(if i=0 then c else 0)*pd 2 f z) ∧
    (∀ i j : Fin 3,j≠0 → g.hess i j=pd i (pd j f) z-(if i=0 then c else 0)*pd 2 (pd j f) z) := by
  let φ:=frozenLeafMap z c
  have pt : φ z=z := (frozen_leaf_map_calculus z c).1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [φ,(frozen_leaf_map_calculus z c).1] using ((frozen_leaf_map_calculus z c).2.1.continuous.continuousAt (x:=z)).tendsto
  intro g
  constructor
  · intro i;exact (frozen_leaf_partial z c (y:=z) (by rw [(frozen_leaf_map_calculus z c).1];exact sf.differentiableAt (by decide)) i).trans (by rw [show frozenLeafMap z c z=z from pt])
  · intro i j hj
    have eq : pd j (f ∘ φ) =ᶠ[𝓝 z] (pd j f) ∘ φ := by
      filter_upwards [lim.eventually (sf.eventually (by norm_num))] with y s
      simpa [hj,φ] using frozen_leaf_partial z c (s.differentiableAt (by decide)) j
    have dj : DifferentiableAt ℝ (pd j f) z := ((sf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    exact (pd_congr eq i).trans ((frozen_leaf_partial z c (y:=z) (by rw [(frozen_leaf_map_calculus z c).1];exact dj) i).trans (by rw [show frozenLeafMap z c z=z from pt]))

/-- The complete metric, including the shift, in the affine shear chart.
Subtracting a constant shift changes no physical measurement. -/
theorem frozen_leaf_metric (z : V) (c : ℝ) (u v Q : V → ℝ) (d : V) (y A B : V) :
    adaptedLeafMetric u v Q d (frozenLeafMap z c y) (frozenLeafLinear c A) (frozenLeafLinear c B)=
      adaptedLeafMetric (u ∘ frozenLeafMap z c) (v ∘ frozenLeafMap z c)
        (fun y=>Q (frozenLeafMap z c y)-c) d y A B := by
  simp [adaptedLeafMetric,frozenLeafLinear,basisVector];ring
end
end Ericksen.OneTwist
