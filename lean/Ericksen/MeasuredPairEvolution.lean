import Ericksen.DevelopedPairGaussCodazzi
import Ericksen.PairedLeafNormalDrift
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The four normal comparisons in original chart derivatives. N,C,B
are squared lengths here, so H is the mixed lapse Hessian divided by
the lapse. The conserved shears carry the squared weights C² and B². -/
def pairedNormalLogAt (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (z : V) : Prop :=
  let N:=Real.exp (2*u z)
  let C:=Real.exp (-(2*u z+2*v z))
  let B:=Real.exp (2*v z)
  let p:=pd 2 P z
  let q:=pd 1 Q z
  let H:=2*pd 1 u z*pd 2 u z+pd 1 u z*pd 2 v z+pd 1 (pd 2 u) z-pd 2 u z*pd 1 v z
  let f:=fun y=>Real.exp (-u y-v y)^4*pd 2 P y
  let g:=fun y=>Real.exp (v y)^4*pd 1 Q y
  (d₁-d₂)*leafDrift P Q f z=2*(d₃-d₂)*N*C*H ∧
  (d₁-d₂)*leafDrift P Q g z= -2*(d₃-d₁)*N*B*H ∧
  (d₃-d₁)*(pd 1 (pd 1 u) z+2*(pd 1 u z)^2+pd 1 u z*pd 1 v z)-
      (d₃*d₁/d₂-d₁)*(C/B)*pd 2 u z*(pd 2 u z+pd 2 v z)=
      (d₁-d₂)/(4*N)*(d₁/d₂*C^2/B*p^2+3*B*q^2) ∧
  (d₃-d₂)*(pd 2 (pd 2 u) z+(pd 2 u z)^2-pd 2 u z*pd 2 v z)+
      (d₃*d₂/d₁-d₂)*(B/C)*pd 1 u z*pd 1 v z=
      (d₂-d₁)/(4*N)*(d₂/d₁*B^2/C*q^2+3*C*p^2)

/-- Measuring the mixed and diagonal evolution laws in the original
time and horizontal directions, with arbitrary values of both shifts. -/
theorem measured_pair_normal_logs {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z)
    (h1 : d₁≠0) (h2 : d₂≠0) (rows : twoRulerLeafRows u v P Q d₁ d₂ d₃ z) :
    pairedNormalLogAt u v P Q d₁ d₂ d₃ z := by
  have diag:=paired_normal_comparison (Real.exp_ne_zero _) (Real.exp_ne_zero _) (Real.exp_ne_zero _) h1 h2 rows.1 rows.2
  have mix:=paired_mixed_evolution rows.1 rows.2
  have hu:=double_leaf_profile (P z) (Q z) su
  have hv:=double_leaf_profile (P z) (Q z) sv
  have hp:=double_leaf_horizontal_jet (P z) (Q z) (P z) sp
  have hq:=double_leaf_horizontal_jet (P z) (Q z) (Q z) sq
  have hx : (1:Fin 3)≠0:=by decide
  have hy : (2:Fin 3)≠0:=by decide
  simp only [hu.1 _ hx,hu.1 _ hy,hv.1 _ hx,hv.1 _ hy,hp.1 _ hy,hq.1 _ hx,
    hu.2 _ _ hx hx,hu.2 _ _ hy hy] at diag
  dsimp only at mix
  rw [hu.1 _ hx,hu.1 _ hy,hv.1 _ hx,hv.1 _ hy,hp.1 _ hy,hq.1 _ hx,hu.2 _ _ hx hy,
    double_leaf_time_column P Q (P z) sp hy,double_leaf_time_column P Q (Q z) sq hx] at mix
  change _ ∧ _ at mix
  have ut : (leafJet (u ∘ doubleLeafMap z (P z) (Q z)) z).grad 0=leafDrift P Q u z :=
    double_leaf_time P Q (su.differentiableAt (by decide))
  have vt : (leafJet (v ∘ doubleLeafMap z (P z) (Q z)) z).grad 0=leafDrift P Q v z :=
    double_leaf_time P Q (sv.differentiableAt (by decide))
  rw [ut,vt] at mix
  obtain ⟨_,_,cc,bb⟩:=leaf_metric_powers (u z) (v z)
  refine ⟨?_,?_,diag.1,diag.2⟩
  · rw [leaf_power_shear_drift P Q ((su.neg.sub sv).differentiableAt (by decide)) sp,first_leaf_log_drift P Q su sv,←cc]
    linear_combination Real.exp (-(2*u z+2*v z))*mix.1
  · rw [leaf_power_shear_drift P Q (sv.differentiableAt (by decide)) sq,←bb]
    linear_combination Real.exp (2*v z)*mix.2
end
end Ericksen.OneTwist
