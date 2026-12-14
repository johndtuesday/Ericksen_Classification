import Ericksen.PairedShearMetricJets
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Constant change of coordinate directions subtracting both shift values
from the time direction. It fixes every horizontal tangent vector. -/
def doubleLeafLinear (c e : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V-(ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).smulRight ![0,c,e]

/-- Affine coordinates centered at a specified evaluation point. -/
def doubleLeafMap (z : V) (c e : ℝ) (y : V) : V := doubleLeafLinear c e (y-z)+z

/-- The centered affine map fixes the mark and has the same derivative throughout. -/
theorem double_leaf_calculus (z : V) (c e : ℝ) :
    doubleLeafMap z c e z=z ∧ ContDiff ℝ ∞ (doubleLeafMap z c e) ∧
      ∀ y,HasFDerivAt (doubleLeafMap z c e) (doubleLeafLinear c e) y := by
  refine ⟨by simp [doubleLeafMap],((doubleLeafLinear c e).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const,?_⟩
  intro y
  simpa [doubleLeafMap] using (((doubleLeafLinear c e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)).add_const z)

/-- Formula for either metric after freezing the two shifts. Only their
values at the mark are subtracted. -/
theorem double_leaf_metric (z : V) (c e : ℝ) (u v P Q : V → ℝ) (w : V) (y S T : V) :
    let φ:=doubleLeafMap z c e
    fullLeafMetric u v P Q w (φ y) (doubleLeafLinear c e S) (doubleLeafLinear c e T)=
      fullLeafMetric (u ∘ φ) (v ∘ φ) (fun x=>P (φ x)-c) (fun x=>Q (φ x)-e) w y S T := by
  simp [fullLeafMetric,doubleLeafLinear];ring

/-- Every horizontal partial commutes with this constant shear at any
point where the original scalar is differentiable. -/
theorem double_leaf_partial {g : V → ℝ} {z y : V} {c e : ℝ} {i : Fin 3} (hi : i≠0)
    (dg : DifferentiableAt ℝ g (doubleLeafMap z c e y)) :
    pd i (g ∘ doubleLeafMap z c e) y=pd i g (doubleLeafMap z c e y) := by
  unfold pd
  rw [(dg.hasFDerivAt.comp y ((double_leaf_calculus z c e).2.2 y)).fderiv,ContinuousLinearMap.comp_apply]
  have col : doubleLeafLinear c e (basisVector i)=basisVector i := by simp [doubleLeafLinear,basisVector,hi,Ne.symm hi]
  rw [col]

/-- The actual horizontal first and second derivatives are identical in
the original and centered charts, also after subtracting a constant. -/
theorem double_leaf_horizontal_jet {g : V → ℝ} {z : V} (c e k : ℝ) (sg : ContDiffAt ℝ 2 g z) :
    let φ:=doubleLeafMap z c e
    let j:=leafJet (fun y=>g (φ y)-k) z
    (∀ i : Fin 3,i≠0 → j.grad i=pd i g z) ∧
    (∀ i m : Fin 3,i≠0 → m≠0 → j.hess i m=pd i (pd m g) z) := by
  intro φ j
  have pt : φ z=z := (double_leaf_calculus z c e).1
  have sm:= (double_leaf_calculus z c e).2.1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [(double_leaf_calculus z c e).1] using (sm.continuous.continuousAt (x:=z)).tendsto
  have deriv (i : Fin 3) (hi : i≠0) : pd i (fun y=>g (φ y)-k) =ᶠ[𝓝 z] (pd i g) ∘ φ := by
    filter_upwards [lim.eventually (sg.eventually (by norm_num))] with y sy
    have dg:=sy.differentiableAt (by decide)
    change pd i (fun y=>(g ∘ φ) y-k) y=_
    rw [show pd i (fun y=>(g ∘ φ) y-k) y=pd i (g ∘ φ) y by unfold pd;rw [((dg.comp y (sm.differentiable (by simp) y)).hasFDerivAt.sub_const k).fderiv]]
    exact double_leaf_partial hi dg
  refine ⟨fun i hi=>(deriv i hi).self_of_nhds.trans (by simp [pt]),?_⟩
  intro i m hi hm
  have dm : DifferentiableAt ℝ (pd m g) z := ((sg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact (pd_congr (deriv m hm) i).trans ((double_leaf_partial (g:=pd m g) (z:=z) (y:=z) (c:=c) (e:=e) hi (by rwa [(double_leaf_calculus z c e).1])).trans (congrArg (pd i (pd m g)) pt))

end
end Ericksen.OneTwist
