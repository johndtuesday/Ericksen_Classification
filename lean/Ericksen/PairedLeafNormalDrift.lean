import Ericksen.IntrinsicLeafRates
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The normal evolution derivative in the original two-shift chart. -/
def leafDrift (P Q g : V → ℝ) (z : V) : ℝ := pd 0 g z-P z*pd 1 g z-Q z*pd 2 g z

/-- The frozen time derivative equals the normal evolution derivative
with the shift values taken at the original mark. -/
theorem double_leaf_time {g : V → ℝ} {z : V} (P Q : V → ℝ) (dg : DifferentiableAt ℝ g z) :
    pd 0 (g ∘ doubleLeafMap z (P z) (Q z)) z=leafDrift P Q g z := by
  let φ:=doubleLeafMap z (P z) (Q z)
  have pt:=(double_leaf_calculus z (P z) (Q z)).1
  have df : DifferentiableAt ℝ g (φ z) := by change DifferentiableAt ℝ g (doubleLeafMap _ _ _ _);rwa [pt]
  have col : doubleLeafLinear (P z) (Q z) (basisVector 0)=basisVector 0-P z • basisVector 1-Q z • basisVector 2 := by
    funext i;fin_cases i <;> simp [doubleLeafLinear,basisVector]
  unfold pd leafDrift
  rw [(df.hasFDerivAt.comp z ((double_leaf_calculus z (P z) (Q z)).2.2 z)).fderiv,ContinuousLinearMap.comp_apply,col,map_sub,map_sub,map_smul,map_smul]
  change _=fderiv ℝ g z (basisVector 0)-P z*fderiv ℝ g z (basisVector 1)-Q z*fderiv ℝ g z (basisVector 2)
  dsimp [φ] at *;rw [pt]

/-- A time-horizontal entry of the centered shift Hessian is the
advective derivative of the actual horizontal partial, with no
differentiation of a frozen shift coefficient. -/
theorem double_leaf_time_column {g : V → ℝ} {z : V} (P Q : V → ℝ) (k : ℝ)
    (sg : ContDiffAt ℝ 2 g z) {i : Fin 3} (hi : i≠0) :
    (leafJet (fun y=>g (doubleLeafMap z (P z) (Q z) y)-k) z).hess 0 i=leafDrift P Q (pd i g) z := by
  let φ:=doubleLeafMap z (P z) (Q z)
  have sm:=(double_leaf_calculus z (P z) (Q z)).2.1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [(double_leaf_calculus z (P z) (Q z)).1] using (sm.continuous.continuousAt (x:=z)).tendsto
  have eq : pd i (fun y=>g (φ y)-k) =ᶠ[𝓝 z] (pd i g) ∘ φ := by
    filter_upwards [lim.eventually (sg.eventually (by norm_num))] with y sy
    have dg:=sy.differentiableAt (by decide)
    change pd i (fun y=>(g ∘ φ) y-k) y=_
    rw [show pd i (fun y=>(g ∘ φ) y-k) y=pd i (g ∘ φ) y by unfold pd;rw [((dg.comp y (sm.differentiable (by simp) y)).hasFDerivAt.sub_const k).fderiv]]
    exact double_leaf_partial hi dg
  have di : DifferentiableAt ℝ (pd i g) z:=((sg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact (pd_congr eq 0).trans (double_leaf_time P Q di)

/-- The drift of a weighted physical shear, including differentiation
of its varying fourth-power coefficient. -/
theorem leaf_power_shear_drift {a S : V → ℝ} {z : V} (P Q : V → ℝ)
    (da : DifferentiableAt ℝ a z) (ss : ContDiffAt ℝ 2 S z) (i : Fin 3) :
    leafDrift P Q (fun y=>Real.exp (a y)^4*pd i S y) z=
      Real.exp (a z)^4*(leafDrift P Q (pd i S) z+4*pd i S z*leafDrift P Q a z) := by
  unfold leafDrift;rw [leaf_power_shear_partial da ss,leaf_power_shear_partial da ss,leaf_power_shear_partial da ss];ring

/-- The negative sum defining the first log length commutes with drift. -/
theorem first_leaf_log_drift {u v : V → ℝ} {z : V} (P Q : V → ℝ) (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) :
    leafDrift P Q (fun y=> -u y-v y) z= -leafDrift P Q u z-leafDrift P Q v z := by
  unfold leafDrift;rw [(first_leaf_log_partials su sv 0).1,(first_leaf_log_partials su sv 1).1,(first_leaf_log_partials su sv 2).1];ring

end
end Ericksen.OneTwist
