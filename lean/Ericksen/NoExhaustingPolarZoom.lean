import Ericksen.RescaledPhysicalObservations
import Ericksen.ReciprocalPolarTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A bounded locally realized tensor germ is analytic at its observation point.
This deduction uses the actual scaled Cartesian ruler equations, including at a zero
bracket at a point away from the zoom center. -/
theorem rescaled_reading_analytic {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {δ M : ℝ} (pd : 0<δ) (pm : 0≤M)
    (g : BasedFrame d) (bd : δ*‖brackets g.state‖≤M) (T : V→Mat) (x : V)
    (ag : (fun v=>T (x+v)) =ᶠ[𝓝 (0:V)] fun v=>inverseStrain (inverseCoord g.chart) (g.point+δ • v)) :
    ∀ i j,AnalyticAt ℝ (fun y=>T y i j) x := by
  let S:=chartReading g.chart d g.axes δ g.point
  obtain ⟨mem,law,read⟩:=rescaled_frame_observation pos inj g δ M pd bd
  obtain ⟨r,pr,ch⟩:=uniform_joint_ruler_charts d (compact_boundedBasedData d (isolated_both_rulers pos inj).1 pm)
  obtain ⟨H,near⟩:=ch (S 0) mem
  have base:=near.self_of_nhds
  have shift : AnalyticAt ℝ (fun y : V=>y-x) x:=analyticAt_id.sub analyticAt_const
  have pt : x-x∈ball (0:V) r:=by simp [pr]
  have ha : AnalyticAt ℝ (fun y : V=>H (y-x,S 0)) x:=(base.1 _ pt).comp (f:=fun y : V=>(y-x,S 0)) (shift.prod analyticAt_const)
  have eq : (fun y=>T (x+y)) =ᶠ[𝓝 (0:V)] fun y=>Frame.stateStrain d (H (y,S 0)):=
    (ag.trans read).trans ((base.2 S rfl law).fun_comp (Frame.stateStrain d)).symm
  have st : Tendsto (fun y : V=>y-x) (𝓝 x) (𝓝 0):=by simpa using shift.continuousAt.tendsto
  intro i j
  apply ((strain_entries_analytic d i j).1 _ trivial |>.comp ha).congr
  filter_upwards [st.eventually eq] with y hy
  simpa using congrArg (fun A : Mat=>A i j) hy.symm

/-- Uniformly bounded physical rulers on every fixed zoom ball cannot coexist
with a high-bracket base in a compact polar slab. Only the reciprocal spatial
marks must stay away from the center. No entire limit, globally injective chart,
limiting translation or acceleration bound is assumed. -/
theorem no_exhausting_polar_zoom {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : ℕ→BasedFrame d) (Y D : Generator 1) (q : V) (cen : D.field q=0)
    (B : Set V) (cp : IsCompact B) (away : (0:V)∉B) (band : ∀ n,(f n).point-q∈B)
    (nz : ∀ n,brackets (f n).state≠0) (high : Tendsto (fun n=>‖brackets (f n).state‖) atTop atTop)
    (phys : ∀ n,∀ᶠ x in 𝓝 (f n).chart.base.coords,
      fderiv ℝ (placed (f n).chart) x (Y.field x)=D.field (placed (f n).chart x))
    (T : ℕ→V→Mat) (M : ℝ) (pm : 0≤M)
    (base : ∀ n,T n =ᶠ[𝓝 (0:V)] fun v=>inverseStrain (inverseCoord (f n).chart) ((f n).point+(f n).scale • v))
    (data : ∀ R : ℝ,∀ᶠ n in atTop,∀ x∈ball (0:V) R,∃ g : BasedFrame d,
      (f n).scale*‖brackets g.state‖≤M ∧
      (fun v=>T n (x+v)) =ᶠ[𝓝 (0:V)] fun v=>inverseStrain (inverseCoord g.chart) (g.point+(f n).scale • v)) : False := by
  obtain ⟨box,tan⟩:=proper_analytic_tangent (isolated_both_rulers pos inj).1 pos inj
  obtain ⟨φ,mono,u,v,nu,nv,cu,cv⟩:=polar_target_velocity_limits pos f Y D q cen B cp away band (fun n=>(phys n).self_of_nhds)
  have mark (a : BasedFrame d) : inverseCoord a.chart a.point=a.chart.base.coords:=congrArg Material.coords (a.chart.leftInv _ a.chart.hasBase)
  obtain ⟨Q,_,_⟩:=tan (f ∘ φ) Y D u v nu nv (fun n=>nz _) (high.comp mono.tendsto_atTop) (by simpa only [mark,Function.comp_apply] using cu) cv (fun n=>phys _)
  let σ:=φ ∘ Q.index
  have seq : Tendsto σ atTop atTop:=(mono.comp Q.increasing).tendsto_atTop
  have ps (n) : 0<(f n).scale:=inv_pos.mpr (norm_pos_iff.mpr (nz n))
  have an (R : ℝ) : ∀ᶠ n in atTop,∀ x∈ball (0:V) R,∀ i j,AnalyticAt ℝ (fun y=>T n y i j) x:=by
    filter_upwards [data R] with n h x hx
    obtain ⟨g,bd,ag⟩:=h _ hx
    exact rescaled_reading_analytic pos inj (ps n) pm g bd (T n) x ag
  have exh (x : V) (R : ℝ) : ∀ᶠ n in atTop,∀ z∈ball (0:V) R,∀ i j,AnalyticAt ℝ (fun v=>T (σ n) (x+v) i j) z:=by
    filter_upwards [seq.eventually (an (‖x‖+R))] with n h z hz i j
    have inB : x+z∈ball 0 (‖x‖+R):=by rw [mem_ball,dist_zero_right];exact (norm_add_le ..).trans_lt (by simpa using hz)
    exact (h _ inB i j).comp (f:=fun v : V=>x+v) (analyticAt_const.add analyticAt_id)
  obtain ⟨A,ana,limit⟩:=entire_physical_zoom_strain pos inj (fun n=>(f (σ n)).scale) (fun n=>ps _) M pm (T ∘ σ) exh (fun x=>by
    filter_upwards [seq.eventually (data (‖x‖+1))] with n h;exact h x (by simp))
  apply polar_zoom_strain_no_entire Q pos inj (fun n=>nz _) A ana
  have on : ∀ᶠ n in atTop,EqOn (T (σ n)) (Frame.stateStrain d ∘ (Q.extension n).map) box.domain:=by
    filter_upwards [seq.eventually (an box.flow.time)] with n hn
    let g:=f (σ n)
    obtain ⟨_,_,localRead⟩:=rescaled_frame_observation pos inj g g.scale 1 (ps _) (by change ‖_‖⁻¹*‖_‖≤1;rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz _))])
    have germ:=((base (σ n)).trans localRead).trans (((Q.extension n).agrees.fun_comp (Frame.stateStrain d)).symm)
    intro x hx;ext i j
    apply (show AnalyticOnNhd ℝ (fun y=>T (σ n) y i j) box.domain from fun y hy=>hn y hy i j).eqOn_of_preconnected_of_eventuallyEq
      (fun y hy=>((strain_entries_analytic d i j).1 _ trivial).comp ((Q.extension n).analytic y hy)) (convex_ball _ _).isPreconnected
      (mem_ball_self box.flow.time_pos) (germ.fun_comp (fun B : Mat=>B i j)) hx
  filter_upwards [ball_mem_nhds (0:V) box.flow.time_pos] with x hx
  ext i j
  have cv:=((strain_entries_analytic d i j).1 _ trivial).continuousAt.tendsto.comp ((Q.all_jets []).tendsto_at hx)
  have eq:=on.mono fun n hn=>congrArg (fun M : Mat=>M i j) (hn hx)
  exact tendsto_nhds_unique (limit x i j) ((cv.congr' (eq.mono fun n h=>h.symm)).mono_left (Ultrafilter.of_le atTop))

end
end Ericksen.Plane.Dilation
