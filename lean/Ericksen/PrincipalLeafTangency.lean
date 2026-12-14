import Ericksen.PhysicalNullLapseExclusion
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- A vanishing normal component and the two physical metric-rate
equations force the full normal coordinate derivative of X to vanish.
Thus X commutes with principal time and takes the lapse to minus gamma
times itself. The normal label and constant rate are arbitrary. -/
theorem physical_leaf_tangent_transport {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (i : Fin 3) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun j=>(d j)⁻¹) X γ y)
    (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y i=0) :
    ∀ᶠ y in 𝓝 F.base.coords,pd i X y=0 ∧ bracket X (fun _=>basisVector i) y=0 ∧
      along X (netLapse L i) y= -γ*netLapse L i y := by
  filter_upwards [law,net.2.2.2,eventually_eventually_nhds.mpr tangent] with y lr data zero
  have r (j) := (data.1 j).differentiableAt (by decide)
  have comp : pd i (fun z=>X z i) y=pd i X y i :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp y lr.1.hasFDerivAt).fderiv) _
  have off : pd i (fun z=>X z i) y=0 := by
    have h:=pd_congr (g:=fun _=> (0:ℝ)) zero i
    simpa only [pd,fderiv_const,ContinuousLinearMap.zero_apply] using h
  have diag:=net_metric_diagonal_rate i (r i) (lr.2 _ (Or.inl rfl))
  have rate : netAxisRate L X γ i y=0 := diag.symm.trans (comp.symm.trans off)
  have full:=net_common_axis_derivative r (inv_injective.comp inj) lr i
  rw [rate,zero_smul] at full
  refine ⟨full,?_,?_⟩
  · unfold bracket;rw [fderiv_const];change 0-pd i X y=0;rw [full,sub_zero]
  · unfold netLapse along;rw [((r i).hasFDerivAt.exp).fderiv]
    change Real.exp (L i y)*along X (L i) y=_
    unfold netAxisRate at rate;linear_combination -Real.exp (L i y)*rate

/-- In affine nonnull coordinates (x,z) with x the lapse, the lapse
reading and the constant diagonal metric equations force the tangential
linear part to be minus gamma times the identity in either signature. -/
theorem null_tangent_affine_jets {A B : V → ℝ} {p : V} {γ e f : ℝ} (nf : f≠0)
    (lapse : ∀ᶠ y in 𝓝 p,A y= -γ*y 1)
    (metric : ∀ᶠ y in 𝓝 p,e*pd 2 A y+f*pd 1 B y=0 ∧ f*pd 2 B y= -γ*f) :
    ∀ᶠ y in 𝓝 p,pd 1 A y= -γ ∧ pd 2 A y=0 ∧ pd 1 B y=0 ∧ pd 2 B y= -γ := by
  filter_upwards [eventually_eventually_nhds.mpr lapse,metric] with y h m
  have row (i : Fin 3) : pd i A y= -γ*basisVector i 1 := by
    rw [pd_congr (g:=fun z : V=> -γ*z 1) h i]
    exact DFunLike.congr_fun (((ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).const_mul (-γ)).fderiv _
  have ax : pd 1 A y= -γ := by simpa [basisVector] using row 1
  have az : pd 2 A y=0 := by simpa [basisVector] using row 2
  obtain ⟨mix,diag⟩:=m
  rw [az,mul_zero,zero_add] at mix
  exact ⟨ax,az,(mul_eq_zero.mp mix).resolve_left nf,mul_left_cancel₀ nf (diag.trans (mul_comm _ _))⟩

/-- Integration in the two spatial directions leaves a single height
translation depending analytically on time under the stated analytic
component hypothesis. At zero rate the restriction is a translation. -/
theorem null_tangent_affine_on_leaves {A B : V → ℝ} {p : V} {γ e f : ℝ} (nf : f≠0)
    (reg : AnalyticAt ℝ B p) (lapse : ∀ᶠ y in 𝓝 p,A y= -γ*y 1)
    (metric : ∀ᶠ y in 𝓝 p,e*pd 2 A y+f*pd 1 B y=0 ∧ f*pd 2 B y= -γ*f) :
    ∃ c : ℝ → ℝ,AnalyticAt ℝ c (p 0) ∧ ∀ᶠ y in 𝓝 p,A y= -γ*y 1 ∧ B y= -γ*y 2+c (y 0) := by
  let R:=fun y : V=>B y+γ*y 2
  have line (y : V) : AnalyticAt ℝ (fun z : V=>γ*z 2) y :=
    analyticAt_const.mul ((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).analyticAt y)
  have st:=null_tangent_affine_jets nf lapse metric
  have jet (i : Fin 3) {y : V} (h : AnalyticAt ℝ B y) : pd i R y=pd i B y+γ*basisVector i 2 := by
    rw [show pd i R y=_ from (null_partial_rules h.differentiableAt (line y).differentiableAt i).1]
    congr 1
    exact DFunLike.congr_fun (((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).const_mul γ).fderiv _
  have eqs : ∀ᶠ y in 𝓝 p,pd 1 R y=0 ∧ pd 2 R y=0 := by
    filter_upwards [reg.eventually_analyticAt,st] with y h j
    simp [jet 1 h,jet 2 h,j.2.2.1,j.2.2.2,basisVector]
  obtain ⟨a,c⟩:=null_leaf_constant (f:=R) (reg.add (line p)) (eqs.mono fun _ h=>h.1) (eqs.mono fun _ h=>h.2)
  refine ⟨R ∘ nullTimeAnchor p,a,?_⟩
  filter_upwards [lapse,c] with y l h
  refine ⟨l,?_⟩;change B y= -γ*y 2+R (nullTimeAnchor p (y 0));rw [←h];dsimp [R];ring

end
end Ericksen.OneTwist
