import Ericksen.NullLeafConstants
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Product rule for a Cartesian coordinate times an analytic scalar. -/
theorem null_coordinate_product {p : V} {f : V → ℝ} (af : AnalyticAt ℝ f p) (i j : Fin 3) :
    pd i (fun y : V => y j*f y) p=basisVector i j*f p+p j*pd i f p := by
  rw [(null_partial_rules (f:=fun y : V => y j) (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).differentiableAt
    af.differentiableAt i).2.2,null_coordinate_partial]

/-- In a time-dependent analytic solution of the flat Lorentz Killing
equations the two coefficients are affine in the spatial coordinates. The
boost and both translations are analytic functions of time alone. -/
theorem null_lorentz_killing_family {p : V} {R S : V → ℝ} (ar : AnalyticAt ℝ R p)
    (as' : AnalyticAt ℝ S p) (rz : pd 2 R =ᶠ[𝓝 p] 0) (sx : pd 1 S =ᶠ[𝓝 p] 0)
    (trace : ∀ᶠ y in 𝓝 p,pd 1 R y+pd 2 S y=0) :
    ∃ α β k : ℝ → ℝ,AnalyticAt ℝ α (p 0) ∧ AnalyticAt ℝ β (p 0) ∧ AnalyticAt ℝ k (p 0) ∧
      ∀ᶠ y in 𝓝 p,R y=α (y 0)+k (y 0)*y 1 ∧ S y=β (y 0)-k (y 0)*y 2 := by
  let K := pd 1 R
  have ak := null_partial_analytic ar 1
  have other : K =ᶠ[𝓝 p] fun y => -pd 2 S y := trace.mono fun _ h => eq_neg_of_add_eq_zero_left h
  have pzero (i : Fin 3) (y : V) : pd i (0 : V → ℝ) y=0 := by simp [pd]
  have kz : pd 2 K =ᶠ[𝓝 p] 0 := by
    filter_upwards [null_partial_congr rz 1,ar.eventually_analyticAt] with y h a
    exact (pd_commute a.contDiffAt 2 1).trans (h.trans (pzero 1 y))
  have kx : pd 1 K =ᶠ[𝓝 p] 0 := by
    filter_upwards [null_partial_congr other 1,null_partial_congr sx 2,as'.eventually_analyticAt] with y h zero a
    have neg := DFunLike.congr_fun (null_partial_analytic a 2).differentiableAt.hasFDerivAt.neg.fderiv (basisVector 1)
    change pd 1 (fun y => -pd 2 S y) y= -pd 1 (pd 2 S) y at neg
    rw [h,neg,pd_commute a.contDiffAt 1 2,zero,pzero,neg_zero];rfl
  obtain ⟨kA,kConst⟩ := null_leaf_constant ak kx kz
  let U := fun y : V => R y-y 1*K y
  let W := fun y : V => S y+y 2*K y
  have av (j : Fin 3) : AnalyticAt ℝ (fun y : V => y j) p := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt _
  have aU : AnalyticAt ℝ U p := ar.sub ((av 1).mul ak)
  have aW : AnalyticAt ℝ W p := as'.add ((av 2).mul ak)
  have rates : ∀ᶠ y in 𝓝 p,pd 1 U y=0 ∧ pd 2 U y=0 ∧ pd 1 W y=0 ∧ pd 2 W y=0 := by
    filter_upwards [ar.eventually_analyticAt,as'.eventually_analyticAt,ak.eventually_analyticAt,kx,kz,rz,sx,trace] with y a b c dx dz r s tr
    have coord (j : Fin 3) : DifferentiableAt ℝ (fun z : V=>z j) y := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).differentiableAt (x:=y)
    have du (i : Fin 3) := (null_partial_rules a.differentiableAt ((coord 1).mul c.differentiableAt) i).2.1
    have dw (i : Fin 3) := (null_partial_rules b.differentiableAt ((coord 2).mul c.differentiableAt) i).1
    change pd 1 K y=0 at dx;change pd 2 K y=0 at dz;change pd 2 R y=0 at r;change pd 1 S y=0 at s
    change pd 1 U y=0 ∧ pd 2 U y=0 ∧ pd 1 W y=0 ∧ pd 2 W y=0
    change pd 1 (fun y=>R y-y 1*pd 1 R y) y=0 ∧ pd 2 (fun y=>R y-y 1*pd 1 R y) y=0 ∧
      pd 1 (fun y=>S y+y 2*pd 1 R y) y=0 ∧ pd 2 (fun y=>S y+y 2*pd 1 R y) y=0
    change pd 1 (pd 1 R) y=0 at dx
    change pd 2 (pd 1 R) y=0 at dz
    rw [du,du,dw,dw,null_coordinate_product c,null_coordinate_product c,null_coordinate_product c,null_coordinate_product c]
    simp [basisVector,dx,dz,r,s];linarith
  obtain ⟨aa,ea⟩ := null_leaf_constant aU (rates.mono fun _ h=>h.1) (rates.mono fun _ h=>h.2.1)
  obtain ⟨ab,eb⟩ := null_leaf_constant aW (rates.mono fun _ h=>h.2.2.1) (rates.mono fun _ h=>h.2.2.2)
  refine ⟨U ∘ nullTimeAnchor p,W ∘ nullTimeAnchor p,K ∘ nullTimeAnchor p,aa,ab,kA,?_⟩
  filter_upwards [ea,eb,kConst] with y u v k
  dsimp only [Function.comp_apply];change K y=K (nullTimeAnchor p (y 0)) at k;rw [←u,←v,←k]; dsimp only [U,W];constructor <;> ring

end
end Ericksen.OneTwist
