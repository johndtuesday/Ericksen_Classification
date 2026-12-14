import Ericksen.PosedAxisRates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Equality on a three-dimensional positive-radius sector determines an
analytic Cartesian germ at the axis. The angle need not cover a full turn. -/
theorem analytic_germ_from_axis_sector {F G : V→V} {z θ : ℝ}
    (af : AnalyticAt ℝ F (![0,0,z] : V)) (ag : AnalyticAt ℝ G (![0,0,z] : V))
    (sector : ∀ᶠ v in 𝓝 (![0,θ,z] : V),0<v 0 → F (F3.source v)=G (F3.source v)) :
    F =ᶠ[𝓝 (![0,0,z] : V)] G := by
  let x:V:=![0,0,z];let t:V:=![0,θ,z]
  have at0 : F3.source t=x:=by ext i;fin_cases i <;> simp [x,t,F3.source,cyl]
  obtain ⟨e,pe,ha⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and ag.eventually_analyticAt)
  let N:=Metric.ball x e
  have hx : x∈N:=Metric.mem_ball_self pe
  have loc : ∀ᶠ v in 𝓝 t,F3.source v∈N:= (F3.source_smooth t).continuousAt.eventually (at0.symm ▸ Metric.isOpen_ball.mem_nhds hx)
  obtain ⟨w,pw,sub⟩:=Metric.mem_nhds_iff.mp (loc.and (eventually_eventually_nhds.mpr sector))
  let v:V:=![w/2,θ,z]
  have pv : 0<v 0:=by change 0<w/2;linarith
  have mem : v∈Metric.ball t w:=by
    apply (dist_pi_lt_iff pw).2;intro i;fin_cases i <;> simp [v,t,Real.dist_eq,abs_of_pos pw,abs_of_pos (show 0<w/2 by linarith)] <;> linarith
  have h:=sub mem
  have seed : F =ᶠ[𝓝 (F3.source v)] G:=by
    rw [←F3.source_map_nhds v pv,Filter.EventuallyEq,Filter.eventually_map]
    filter_upwards [h.2,(continuous_apply 0).continuousAt (lt_mem_nhds pv)] with q eq pos
    exact eq pos
  have left : AnalyticOnNhd ℝ F N:=fun y hy=>(ha hy).1
  have right : AnalyticOnNhd ℝ G N:=fun y hy=>(ha hy).2
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
    (fun y hy=>left.eqOn_of_preconnected_of_eventuallyEq right (convex_ball x e).isPreconnected h.1 seed hy)

/-- An analytic physical placement in fixed Euclidean poses, agreeing with
an F3 positive-radius sector at a simultaneous collapse, has exactly the
Cartesian twisted-axis germ. The drift, angular frequency, and axial scale
are forced by the physical derivative and volume equation. -/
theorem posed_axis_sector_return {c : Chart} (g h : Motion) {A k δ a b z θ : ℝ}
    (pos : 0<A) (vol : A*(k*b-δ*a)=1) (an : AnalyticAt ℝ (placed c) (g.act (![0,0,z] : V)))
    (sector : let f:=Family.cylinderCylinder A 0 k δ a b vol
      ∀ᶠ v in 𝓝 (![0,θ,z] : V),0<v 0 → placed c (g.act (f.source v))=h.act (f.current v)) :
    a=0 ∧ (k=1 ∨ k= -1) ∧ b=1/(A*k) ∧ ∀ᶠ y in 𝓝 (![0,0,z] : V),placed c (g.act y)=h.act (twistedAxisMap A k δ b y) := by
  let x:V:=![0,0,z];let t:V:=![0,θ,z];let f:=Family.cylinderCylinder A 0 k δ a b vol
  let F:=h.undo ∘ placed c ∘ g.act
  have ga : AnalyticAt ℝ g.act x:=((Cartesian.linear g.Q).analyticAt _).add analyticAt_const
  have hu (v : V) : AnalyticAt ℝ h.undo v:=((Cartesian.linear h.Q.transpose).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have af : AnalyticAt ℝ F x:=(hu _).comp (an.comp ga)
  have S : ∀ᶠ v in 𝓝 t,0<v 0 → F (f.source v)=f.current v:=sector.mono fun v hv p=>(congrArg h.undo (hv p)).trans (h.undo_act _)
  have rays : ∀ᶠ s : ℝ in 𝓝 0,∀ᶠ r : ℝ in 𝓝[>] 0,F (f.source ![r,θ+s,z])=f.current ![r,θ+s,z]:=by
    let v (s r : ℝ) : V:=![r,θ+s,z]
    have atS : Continuous (fun s=>v s 0):=by apply continuous_pi;intro i;fin_cases i <;> dsimp [v] <;> fun_prop
    have center : v 0 0=t:=by simp [v,t]
    have ts : Tendsto (fun s=>v s 0) (𝓝 0) (𝓝 t):=center ▸ atS.continuousAt.tendsto
    filter_upwards [ts.eventually (eventually_eventually_nhds.mpr S)] with s hs
    have atR : Continuous (v s):=by apply continuous_pi;intro i;fin_cases i <;> dsimp [v] <;> fun_prop
    filter_upwards [atR.continuousAt.continuousWithinAt.tendsto.eventually hs,self_mem_nhdsWithin] with r hr pos'
    exact hr pos'
  obtain ⟨drift,freq,ax,row⟩:=axis_rates_of_cartesian_germ F pos vol af.differentiableAt rays
  have eq:=analytic_germ_from_axis_sector af ((twisted_axis_cartesian pos freq δ b).1 x) (θ:=θ) (S.mono fun v hv p=>
    (hv p).trans (row (v 0) p.le (v 1) (v 2)).symm)
  refine ⟨drift,freq,ax,eq.mono fun y e=>?_⟩
  exact (h.act_undo _).symm.trans (congrArg h.act e)
end
end Ericksen.Variable
