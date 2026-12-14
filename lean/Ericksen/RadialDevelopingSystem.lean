import Ericksen.AnalyticTransportResolvent
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Frame Ericksen.Plane
noncomputable section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Any actual solution of the linear radial equation on the entire closed
segment agrees at its endpoint with the canonical Volterra construction. -/
theorem radial_transport_agrees (A : C(D × D,E →L[ℝ] E)) (e : E) (z : D) (g : ℝ → E)
    (base : g 0=e) (law : ∀ t∈Icc (0:ℝ) 1,HasDerivAt g (A (t • z,z) (g t)) t) :
    radialEndpoint A e z=g 1 := by
  let B:=A.comp (radialArgument z)
  let v : Arc E:=⟨fun t=>g t,continuous_iff_continuousAt.mpr fun t=>
    (law t.val t.property).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have integral : v=constantArc e+transportKernel B v := by
    ext t
    let F:= (pathLinearAction (I:=UnitTime) (E:=E) (F:=E)) B v
    have cF : Continuous (fun s=>F (clampTime s)):=F.continuous.comp continuous_projIcc
    have eq (s : ℝ) (hs : s∈uIcc 0 t.val) : HasDerivAt g (F (clampTime s)) s := by
      rw [uIcc_of_le t.property.1] at hs
      have mem : s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.trans t.property.2⟩
      rw [show clampTime s=⟨s,mem⟩ from projIcc_of_mem _ mem]
      exact law s mem
    have ft:=intervalIntegral.integral_eq_sub_of_hasDerivAt eq (cF.intervalIntegrable ..)
    change g t.val=e+∫ s in (0:ℝ)..t.val,F (clampTime s)
    rw [ft,base];abel
  exact DFunLike.congr_fun ((transport_solution_iff B e v).mpr integral) (1:UnitTime)

/-- An actual differentiable solution germ of a globally analytic linear
connection system extends as an analytic function on the whole vector
space. The initial value is the one in the supplied germ. -/
theorem analytic_extension_of_linear_germ (A : C(D × D,E →L[ℝ] E)) (an : ∀ p,AnalyticAt ℝ A p)
    (g : D → E) (law : ∀ᶠ x in 𝓝 0,DifferentiableAt ℝ g x ∧ ∀ v,fderiv ℝ g x v=A (x,v) (g x)) :
    (∀ z,AnalyticAt ℝ (radialEndpoint A (g 0)) z) ∧ radialEndpoint A (g 0) =ᶠ[𝓝 0] g := by
  refine ⟨radial_endpoint_analytic A an _,?_⟩
  filter_upwards [net_segment_near law] with z hz
  have eq:=radial_transport_agrees A (g 0) z (fun t=>g (t • z)) (by simp) (by
    intro t ht
    have h:=hz (⟨t,ht⟩:unitInterval)
    simp only [zero_add] at h
    have dg:=(h.1.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const z))
    exact (h.2 z) ▸ dg)
  simpa using eq

/-- The analytic extension satisfies every direction of the original system
on the full parameter space, for the prescribed initial germ. -/
theorem global_linear_germ_equations (A : C(D × D,E →L[ℝ] E)) (an : ∀ p,AnalyticAt ℝ A p)
    (g : D → E) (law : ∀ᶠ x in 𝓝 0,DifferentiableAt ℝ g x ∧ ∀ v,fderiv ℝ g x v=A (x,v) (g x))
    (v z : D) : let G:=radialEndpoint A (g 0)
    fderiv ℝ G z v=A (z,v) (G z) := by
  let G:=radialEndpoint A (g 0)
  obtain ⟨ag,eq⟩:=analytic_extension_of_linear_germ A an g law
  have left : AnalyticOnNhd ℝ (fun x=>fderiv ℝ G x v) univ := fun x _=>
    ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (ag x).fderiv
  have right : AnalyticOnNhd ℝ (fun x=>A (x,v) (G x)) univ := by
    intro x _
    exact ((ContinuousLinearMap.apply ℝ E (E:=E)).analyticAt_bilinear _).comp
      (f:=fun x=>(G x,A (x,v))) ((ag x).prod ((an (x,v)).comp (f:=fun y=>(y,v)) (analyticAt_id.prod analyticAt_const)))
  have localEq : (fun x=>fderiv ℝ G x v) =ᶠ[𝓝 0] (fun x=>A (x,v) (G x)) := by
    filter_upwards [eq,eq.fderiv (𝕜:=ℝ),law] with x h d l
    exact (DFunLike.congr_fun d v).trans ((l.2 v).trans (congrArg (A (x,v)) h.symm))
  exact congrFun (left.eq_of_eventuallyEq right localEq) z
end
end Ericksen.OneTwist
