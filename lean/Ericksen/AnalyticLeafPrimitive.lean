import Ericksen.AnalyticPathSubstitution
import Ericksen.NetNullPoleCovector
namespace Ericksen.OneTwist
noncomputable section
open Set Filter Topology Metric Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane

/-- The leafwise radial primitive is jointly analytic at the marked point
whenever the covector field is analytic there. Only the local germ is used. -/
theorem analytic_leaf_slice {z : V} (b : C(V,V →L[ℝ] ℝ)) (an : AnalyticAt ℝ b z) :
    AnalyticAt ℝ (leafSlicePotential b z) z := by
  obtain ⟨R,aR,eq⟩ := analytic_uniform_path_reading an
  let H := fun y : V => leafRayLinear (y-z)
  have h : AnalyticAt ℝ H z := (leafRayLinear.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hz : H z = 0 := by simp [H]
  have ar := (hz ▸ aR : AnalyticAt ℝ R (H z)).comp h
  have ah : AnalyticAt ℝ (fun y => leafHorizontal (y-z)) z := (leafHorizontal.analyticAt _).comp (f:=fun y : V => y-z) (analyticAt_id.sub analyticAt_const)
  have mean : AnalyticAt ℝ (fun y => leafPathMean (R (H y))) z := ((leafPathMean (E:=V →L[ℝ] ℝ)).analyticAt _).comp ar
  have a := ((ContinuousLinearMap.apply ℝ ℝ (E:=V)).analyticAt_bilinear _).comp (ah.prod mean)
  apply a.congr
  filter_upwards [(hz ▸ h.continuousAt.tendsto : Tendsto H (𝓝 z) (𝓝 0)).eventually eq] with y hy
  have e : R (H y)=b.comp (leafRay z y) := ContinuousMap.ext (fun s => hy s)
  change leafPathMean (R (H y)) _=_
  rw [e]; rfl

/-- A leafwise closed analytic one-form has a primitive analytic in both
leaf coordinates and in the unconstrained transverse coordinate on the same germ. -/
theorem analytic_horizontal_leaf_primitive {a : LeafForm} {z : V} (an : AnalyticAt ℝ a z)
    (closed : ∀ᶠ y in 𝓝 z,∀ v w : V,v 0=0 → w 0=0 → leafExterior a y v w=0) :
    ∃ f : V → ℝ,AnalyticAt ℝ f z ∧ ∀ᶠ y in 𝓝 z,∀ v : V,v 0=0 → fderiv ℝ f y v=a y v := by
  obtain ⟨b,sb,cpt,agree⟩:=leaf_form_cutoff (an.eventually_analyticAt.mono fun _ h => h.contDiffAt)
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp ((eventually_eventually_nhds.mpr agree).and closed)
  let B : C(V,V →L[ℝ] ℝ):=⟨b,sb.continuous⟩
  refine ⟨leafSlicePotential B z,analytic_leaf_slice B (an.congr agree.symm),?_⟩
  filter_upwards [ball_mem_nhds z pr] with y hy
  intro v hv
  apply (leaf_slice_tangent B sb cpt pr hy ?_ v hv).trans
  · exact DFunLike.congr_fun (sub hy).1.self_of_nhds v
  intro x hx u w hu hw
  change fderiv ℝ b x u w-fderiv ℝ b x w u=0
  rw [(show b =ᶠ[𝓝 x] a from (sub hx).1).fderiv_eq];exact (sub hx).2 u w hu hw

/-- In coordinates (time, x, z), one equality of mixed readings suffices
to integrate two analytic scalar rows as the x and z derivatives of one
jointly analytic scalar. There is no equation in the time direction. -/
theorem analytic_pair_primitive {f g : V → ℝ} {p : V} (af : AnalyticAt ℝ f p)
    (ag : AnalyticAt ℝ g p) (closed : pd 2 f =ᶠ[𝓝 p] pd 1 g) :
    ∃ w : V → ℝ,AnalyticAt ℝ w p ∧ pd 1 w =ᶠ[𝓝 p] f ∧ pd 2 w =ᶠ[𝓝 p] g := by
  let X := (ContinuousLinearMap.proj (1 : Fin 3) : V →L[ℝ] ℝ)
  let Z := (ContinuousLinearMap.proj (2 : Fin 3) : V →L[ℝ] ℝ)
  let a : LeafForm := fun y => f y • X + g y • Z
  have ana : AnalyticAt ℝ a p := (af.smul analyticAt_const).add (ag.smul analyticAt_const)
  have row (v : V) (hv : v 0=0) : v=v 1 • basisVector 1 + v 2 • basisVector 2 := by
    funext i; fin_cases i <;> simp [basisVector,hv]
  obtain ⟨w,aw,dw⟩ := analytic_horizontal_leaf_primitive ana (by
    filter_upwards [af.eventually_analyticAt,ag.eventually_analyticAt,closed] with y df dg eq
    intro u v hu hv
    have d := ((df.differentiableAt.hasFDerivAt.smul_const X).add (dg.differentiableAt.hasFDerivAt.smul_const Z)).fderiv
    have read (u v : V) : fderiv ℝ a y u v = fderiv ℝ f y u * v 1 + fderiv ℝ g y u * v 2 := by
      rw [show fderiv ℝ a y=_ from d];rfl
    have expand (F : V → ℝ) (v : V) (hv : v 0=0) : fderiv ℝ F y v=v 1*pd 1 F y+v 2*pd 2 F y := by
      conv_lhs => rw [row v hv,map_add,map_smul,map_smul]
      rfl
    simp only [leafExterior,read,expand f u hu,expand f v hv,expand g u hu,expand g v hv,eq];ring)
  refine ⟨w,aw,?_,?_⟩
  · filter_upwards [dw] with y hy
    simpa [a,X,Z,basisVector,pd] using hy (basisVector 1) (by simp [basisVector])
  · filter_upwards [dw] with y hy
    simpa [a,X,Z,basisVector,pd] using hy (basisVector 2) (by simp [basisVector])

/-- Two closed rows of a symmetric analytic covariant matrix on time slices
are the three spatial Hessian entries of a single jointly analytic germ. -/
theorem analytic_leaf_hessian {A B C : V → ℝ} {p : V}
    (a : AnalyticAt ℝ A p) (b : AnalyticAt ℝ B p) (c : AnalyticAt ℝ C p)
    (ab : pd 2 A =ᶠ[𝓝 p] pd 1 B) (bc : pd 2 B =ᶠ[𝓝 p] pd 1 C) :
    ∃ w : V → ℝ,AnalyticAt ℝ w p ∧ pd 1 (pd 1 w) =ᶠ[𝓝 p] A ∧
      pd 2 (pd 1 w) =ᶠ[𝓝 p] B ∧ pd 2 (pd 2 w) =ᶠ[𝓝 p] C := by
  obtain ⟨u,au,ux,uz⟩ := analytic_pair_primitive a b ab
  obtain ⟨v,av,vx,vz⟩ := analytic_pair_primitive b c bc
  obtain ⟨w,aw,wx,wz⟩ := analytic_pair_primitive au av (uz.trans vx.symm)
  have d {f g : V → ℝ} (h : f =ᶠ[𝓝 p] g) (i : Fin 3) : pd i f =ᶠ[𝓝 p] pd i g :=
    (eventually_eventually_nhds.mpr h).mono fun _ e => pd_congr e i
  exact ⟨w,aw,(d wx 1).trans ux,(d wx 2).trans uz,(d wz 2).trans vz⟩

end
end Ericksen.OneTwist
