import Ericksen.WorkParameterPlane
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Frame Ericksen.Local
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two coordinate readings of a differentiable surface are the
Cartesian differential applied to the two unit coordinate increments. -/
theorem plane_clock_partials {S : ℝ × ℝ → E} {p : ℝ × ℝ} (h : DifferentiableAt ℝ S p) :
    HasDerivAt (fun s=>S (s,p.2)) (fderiv ℝ S p (1,0)) p.1 ∧
    HasDerivAt (fun t=>S (p.1,t)) (fderiv ℝ S p (0,1)) p.2 :=
  ⟨h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)),
   h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))⟩

/-- Two analytic derivative residuals that vanish near the origin of a
parameter plane vanish everywhere. The comparison surface is required
only to agree locally and have the stated coordinate derivatives there. -/
theorem analytic_clock_continuation [CompleteSpace E] {S W A B : ℝ × ℝ → E}
    (an : ∀ p,AnalyticAt ℝ S p) (a : ∀ p,AnalyticAt ℝ A p) (b : ∀ p,AnalyticAt ℝ B p)
    (same : S =ᶠ[𝓝 0] W) (localLaw : ∀ᶠ p in 𝓝 0,
      HasDerivAt (fun s=>W (s,p.2)) (A p) p.1 ∧ HasDerivAt (fun t=>W (p.1,t)) (B p) p.2)
    (p : ℝ × ℝ) : HasDerivAt (fun s=>S (s,p.2)) (A p) p.1 ∧ HasDerivAt (fun t=>S (p.1,t)) (B p) p.2 := by
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 0,fderiv ℝ S q (1,0)=A q ∧ fderiv ℝ S q (0,1)=B q := by
    filter_upwards [eventually_eventually_nhds.mpr same, localLaw] with q eq law
    have x : Tendsto (fun s : ℝ=>(s,q.2)) (𝓝 q.1) (𝓝 q) := (continuousAt_id.prodMk continuousAt_const).tendsto
    have y : Tendsto (fun t : ℝ=>(q.1,t)) (𝓝 q.2) (𝓝 q) := (continuousAt_const.prodMk continuousAt_id).tendsto
    have h:=plane_clock_partials (an q).differentiableAt
    exact ⟨h.1.unique (law.1.congr_of_eventuallyEq (x.eventually eq)),
      h.2.unique (law.2.congr_of_eventuallyEq (y.eventually eq))⟩
  have propagate (v : ℝ × ℝ) (T : ℝ × ℝ → E) (reg : ∀ q,AnalyticAt ℝ T q)
      (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ S q v=T q) : fderiv ℝ S p v=T p := by
    have dv : AnalyticOnNhd ℝ (fun q=>fderiv ℝ S q v) univ :=
      fun q _=>((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (an q).fderiv
    exact congrFun (dv.eq_of_eventuallyEq (fun q _=>reg q) eq) p
  have h:=plane_clock_partials (an p).differentiableAt
  rwa [propagate _ A a (near.mono fun _ h=>h.1),propagate _ B b (near.mono fun _ h=>h.2)] at h

/-- A locally compatible work and speed germ gives a solution of both
lifted material equations at every point of the real parameter plane. -/
theorem work_plane_law_everywhere {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (W : ℝ × ℝ → Vec 6 × V) (law : ∀ᶠ p in 𝓝 0,workPlaneLaw d γ W p) (p : ℝ × ℝ) :
    workPlaneLaw d γ (workParameterPlane pos inj γ (W 0)) p := by
  let S:=workParameterPlane pos inj γ (W 0)
  have same:=work_parameter_matches_germ pos inj γ W law
  have an := work_parameter_plane_analytic pos inj γ (W 0)
  apply analytic_clock_continuation an (fun q=>(work_lift_field_analytic d γ 0 _).comp (an q))
    (fun q=>(work_lift_field_analytic d γ 1 _).comp (an q)) same _ p
  filter_upwards [same,law] with q eq l
  simpa only [Function.comp_apply,eq] using l
end
end Ericksen.OneTwist
