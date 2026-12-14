import Ericksen.MeasuredPairedLeafRows
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The derivative of the weighted horizontal shear for either label. -/
theorem leaf_power_shear_partial {v S : V → ℝ} {z : V} (dv : DifferentiableAt ℝ v z)
    (ss : ContDiffAt ℝ 2 S z) (i j : Fin 3) :
    pd i (fun y=>Real.exp (v y)^4*pd j S y) z=
      Real.exp (v z)^4*(pd i (pd j S) z+4*pd j S z*pd i v z) := by
  have ds : DifferentiableAt ℝ (pd j S) z := ((ss.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have e:=DFunLike.congr_fun (((hasDerivAt_pow 4 (Real.exp (v z))).comp_hasFDerivAt z dv.hasFDerivAt.exp).mul ds.hasFDerivAt).fderiv (basisVector i)
  change pd i (fun y=>Real.exp (v y)^4*pd j S y) z=_ at e
  rw [e];simp [pd];ring

/-- The first two pure derivatives of the first horizontal log length
log A = −u−v in the original coordinates. -/
theorem first_leaf_log_partials {u v : V → ℝ} {z : V} (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (i : Fin 3) :
    let a:=fun y=> -u y-v y
    pd i a z= -pd i u z-pd i v z ∧ pd i (pd i a) z= -pd i (pd i u) z-pd i (pd i v) z := by
  have sub {f g : V → ℝ} {y : V} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
      pd i (fun x=> -f x-g x) y= -pd i f y-pd i g y := by
    unfold pd;rw [(df.hasFDerivAt.neg.sub dg.hasFDerivAt).fderiv];rfl
  have eq : pd i (fun x=> -u x-v x) =ᶠ[𝓝 z] fun x=> -pd i u x-pd i v x := by
    filter_upwards [su.eventually (by norm_num),sv.eventually (by norm_num)] with y a b
    exact sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  have reg {g : V → ℝ} (s : ContDiffAt ℝ 2 g z) : DifferentiableAt ℝ (pd i g) z :=
    ((s.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact ⟨eq.self_of_nhds,(pd_congr eq i).trans (sub (reg su) (reg sv))⟩

/-- One contribution to the intrinsic Gaussian curvature of a diagonal
leaf metric, expressed in the logarithms of its two lengths. -/
theorem leaf_intrinsic_log_rate {a b : V → ℝ} {z : V} (sa : ContDiffAt ℝ 2 a z) (sb : ContDiffAt ℝ 2 b z) (i : Fin 3) :
    let A:=fun y=>Real.exp (a y)
    let B:=fun y=>Real.exp (b y);
    -pd i (fun y=>pd i B y/A y) z/(A z*B z)=
      -(pd i (pd i b) z+(pd i b z-pd i a z)*pd i b z)/Real.exp (2*a z) := by
  intro A B
  have eq : (fun y=>pd i B y/A y) =ᶠ[𝓝 z] fun y=>Real.exp (b y-a y)*pd i b y := by
    filter_upwards [sb.eventually (by norm_num)] with y h
    change pd i (fun x=>Real.exp (b x)) y/Real.exp (a y)=_
    rw [show pd i (fun x=>Real.exp (b x)) y=Real.exp (b y)*pd i b y by
      unfold pd;rw [(h.differentiableAt (by decide)).hasFDerivAt.exp.fderiv];rfl,Real.exp_sub];ring
  have db := sb.differentiableAt (by decide)
  have da := sa.differentiableAt (by decide)
  have dj := ((sb.fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : V=>basisVector i) z)).differentiableAt le_rfl
  have pr:= DFunLike.congr_fun (((db.hasFDerivAt.sub da.hasFDerivAt).exp.mul dj.hasFDerivAt).fderiv) (basisVector i)
  change pd i (fun x=>Real.exp (b x-a x)*pd i b x) z=_ at pr
  rw [pd_congr eq i,pr]
  simp [A,B,pd,Real.exp_sub,show (2:ℝ)*a z=a z+a z by ring,Real.exp_add]
  field_simp [Real.exp_ne_zero];ring_nf;rfl

/-- The three positive squared lengths with their exact volume
normalization and the fourth powers occurring in the shear terms. -/
theorem leaf_metric_powers (u v : ℝ) :
    let N:=Real.exp (2*u)
    let C:=Real.exp (-(2*u+2*v))
    let B:=Real.exp (2*v)
    N*C*B=1 ∧ C=Real.exp (2*(-u-v)) ∧ C^2=Real.exp (-u-v)^4 ∧ B^2=Real.exp v^4 := by
  intro N C B
  have hc : C=Real.exp (-u-v)*Real.exp (-u-v) := by
    rw [←Real.exp_add];dsimp [C];congr 1;ring
  have hb : B=Real.exp v*Real.exp v := by rw [←Real.exp_add];dsimp [B];congr 1;ring
  refine ⟨?_,by dsimp [C];congr 1;ring,by rw [hc];ring,by rw [hb];ring⟩
  dsimp [N,C,B];rw [←Real.exp_add,←Real.exp_add,show 2*u+ -(2*u+2*v)+2*v=0 by ring,Real.exp_zero]
end
end Ericksen.OneTwist
