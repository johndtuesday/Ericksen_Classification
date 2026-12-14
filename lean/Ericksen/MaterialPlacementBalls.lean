import Ericksen.MaterialRulerSystem
import Ericksen.MatchedAngularAlternatives

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- One material radius works for the complete augmented state of every
physical frame in a bounded bracket band at a positive simple spectrum. -/
theorem material_uniform_readings {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {M : ℝ} (hm : 0≤M) :
    ∃ r>0,∀ f : BasedFrame d,‖brackets f.state‖≤M →
      ∃ X : V → RulerData × V,AnalyticOnNhd ℝ X (ball 0 r) ∧ X =ᶠ[𝓝 0] materialReadings f := by
  have K:=compact_boundedBasedData d (isolated_both_rulers pos inj).1 hm
  obtain ⟨r,pr,ext⟩:=compact_analytic_germ_radius (materialRulerRate d) (materialRulerArcLift d)
    (K.prod (isCompact_singleton (x:=(0:V))))
  exact ⟨r,pr,fun f bd=>ext (materialReadings f) (material_reading_germ f pos inj bd).1 (material_reading_germ f pos inj bd).2⟩

/-- Analytic forward placement on a material ball. It preserves the original
forward germ at its center and has unit volume throughout the ball. -/
structure MaterialPlacementBall {d : V} (f : BasedFrame d) (r : ℝ) where
  forward : V → V
  analytic : AnalyticOnNhd ℝ forward (ball f.chart.base.coords r)
  agrees : forward =ᶠ[𝓝 f.chart.base.coords] placed f.chart
  volume : ∀ x∈ball f.chart.base.coords r,(jac forward x).det=1
  axes : V → Mat
  axes_analytic : ∀ i j,AnalyticOnNhd ℝ (fun x=>axes x i j) (ball f.chart.base.coords r)
  axes_agree : axes =ᶠ[𝓝 f.chart.base.coords] f.axes ∘ placed f.chart

/-- A bounded bracket norm yields a common positive radius measured directly
in the material ruler. This conclusion also applies to the zero bracket. -/
theorem material_uniform_placement_ball {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {M : ℝ} (hm : 0≤M) :
    ∃ r>0,∀ f : BasedFrame d,‖brackets f.state‖≤M → Nonempty (MaterialPlacementBall f r) := by
  obtain ⟨r,pr,ext⟩:=material_uniform_readings pos inj hm
  refine ⟨r,pr,?_⟩;intro f bd
  obtain ⟨X,reg,ag⟩:=ext f bd
  let o:=f.chart.base.coords
  let F:=fun x : V=>f.point+(X (x-o)).2
  have an : AnalyticOnNhd ℝ F (ball o r):=by
    intro x hx
    have hy : x-o∈ball (0:V) r:=by simpa [mem_ball,dist_eq_norm] using hx
    exact analyticAt_const.add (analyticAt_snd.comp ((reg _ hy).comp (f:=fun t : V=>t-o) (analyticAt_id.sub analyticAt_const)))
  have back : Tendsto (fun x : V=>x-o) (𝓝 o) (𝓝 0):=by simpa using (continuous_id.sub continuous_const).continuousAt (x:=o) |>.tendsto (f:=fun x : V=>x-o)
  have germ : F =ᶠ[𝓝 o] placed f.chart:=by
    filter_upwards [back.eventually ag] with x h
    change f.point+(X (x-o)).2=_
    rw [h];change f.point+(placed f.chart (o+(x-o))-f.point)=_
    rw [show o+(x-o)=x by abel];abel
  obtain ⟨P,op,mem,_,vol⟩:=f.inc.1
  have localVol : (fun x=>(jac F x).det) =ᶠ[𝓝 o] fun _=>1:=by
    filter_upwards [germ.fderiv (𝕜:=ℝ),op.mem_nhds mem] with x eq hx
    rw [show jac F x=jac (placed f.chart) x from congrArg (fun L : V →L[ℝ] V=>fun i j=>L (basisVector j) i) eq]
    exact vol x hx
  have jacAn : AnalyticOnNhd ℝ (fun y=>(jac F y).det) (ball o r):=fun z hz=>analytic_jac_det (an z hz)
  let axes:=fun x : V=>stateAxes d (X (x-o)).1
  have ax i j : AnalyticOnNhd ℝ (fun x=>axes x i j) (ball o r):=by
    intro x hx
    have hy : x-o∈ball (0:V) r:=by simpa [mem_ball,dist_eq_norm] using hx
    exact (state_axes_analytic d i j _ trivial).comp ((analyticAt_fst.comp (reg _ hy)).comp (f:=fun t : V=>t-o) (analyticAt_id.sub analyticAt_const))
  have axesEq : axes =ᶠ[𝓝 o] f.axes ∘ placed f.chart:=by
    filter_upwards [back.eventually ag] with x h
    dsimp only [axes];rw [h]
    ext i j
    change (f.axes (f.point+(1:ℝ) • (placed f.chart (o+(x-o))-f.point)) i j*Real.sqrt (d j))/Real.sqrt (d j)=_
    rw [one_smul,show o+(x-o)=x by abel,show f.point+(placed f.chart x-f.point)=placed f.chart x by abel,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (pos j)).ne']
    rfl
  exact ⟨⟨F,an,germ,fun x hx=>jacAn.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self pr) localVol hx,axes,ax,axesEq⟩⟩

/-- Germwise matching of proper generators extends as an exact differential
identity throughout every marked analytic material ball. -/
theorem material_ball_match {d r} {f : BasedFrame d} (P : MaterialPlacementBall f r) (pr : 0<r)
    (Y D : Generator 1) (match_ : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∀ x∈ball f.chart.base.coords r,fderiv ℝ P.forward x (Y.field x)=D.field (P.forward x) := by
  have fa (G : Generator 1) (x : V) : AnalyticAt ℝ G.field x:=by
    change AnalyticAt ℝ (fun y : V=>(1:ℝ) • y+G.rotation y+G.translation) x
    simp only [one_smul]
    exact (analyticAt_id.add (G.rotation.analyticAt x)).add analyticAt_const
  have left : AnalyticOnNhd ℝ (fun x=>fderiv ℝ P.forward x (Y.field x)) (ball f.chart.base.coords r):=by
    intro x hx;exact (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V).analyticAt_bilinear _ |>.comp ((fa Y x).prod (P.analytic x hx).fderiv)
  have right : AnalyticOnNhd ℝ (fun x=>D.field (P.forward x)) (ball f.chart.base.coords r):=fun x hx=>(fa D _).comp (P.analytic x hx)
  apply left.eqOn_of_preconnected_of_eventuallyEq right (convex_ball _ _).isPreconnected (mem_ball_self pr)
  filter_upwards [P.agrees,P.agrees.fderiv (𝕜:=ℝ),match_] with x h j eq
  rw [h,j];exact eq

end
end Ericksen.Plane.Dilation
