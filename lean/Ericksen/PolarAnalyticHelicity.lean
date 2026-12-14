import Ericksen.MarkedOpenTubeVanishing
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Metric Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff
local instance : NormedAddCommGroup Mat := inferInstanceAs (NormedAddCommGroup (Fin 3→V))
local instance : NormedSpace ℝ Mat := inferInstanceAs (NormedSpace ℝ (Fin 3→V))

/-- At a positive simple-spectrum physical mark the actual forward placement is analytic. -/
theorem pole_placed_analytic {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d) :
    AnalyticAt ℝ (placed f.chart) f.chart.base.coords := by
  obtain ⟨r,pr,balls⟩:=material_uniform_placement_ball pos inj (norm_nonneg (brackets f.state))
  obtain ⟨B⟩:=balls f le_rfl
  exact (B.analytic _ (mem_ball_self pr)).congr B.agrees

/-- The interpolated material projector of an analytic Cartesian placement has analytic entries. -/
theorem pole_projector_entries_analytic (d : V) (i : Fin 3) {F : V→V} {x : V}
    (an : AnalyticAt ℝ F x) (a b : Fin 3) : AnalyticAt ℝ (fun y=>materialProjectorStress d F i y a b) x := by
  have J (k m : Fin 3) : AnalyticAt ℝ (fun y=>chartJac F y k m) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector m)).analyticAt _).comp (analyticAt_pi_iff.mp an k).fderiv
  have C (k m : Fin 3) : AnalyticAt ℝ (fun y=>pullMetric F y k m) x :=
    Finset.univ.analyticAt_sum fun b _=>(J b k).mul (J b m)
  have ma : AnalyticAt ℝ (fun y=>(pullMetric F y : Fin 3→V)) x :=
    analyticAt_pi_iff.mpr fun k=>analyticAt_pi_iff.mpr (C k)
  unfold materialProjectorStress principalProjector
  apply AnalyticAt.add
  · apply AnalyticAt.add
    · exact analyticAt_const.mul (C a b)
    · exact analyticAt_const.mul ((jet_stress_analytic true a b (pullMetric F x)).comp ma)
  · exact analyticAt_const

/-- The signed chart helicity agrees locally with the intrinsic scalar of the actual projector. -/
theorem pole_based_projector_helicity_germ {d} (pos : ∀ j,0<d j) (inj : Function.Injective d) (f : BasedFrame d) (j : Fin 3) :
    poleProjectorHelicity (materialProjectorStress d (placed f.chart) j) =ᶠ[𝓝 f.chart.base.coords] directorHelicity (poleDirector f j) := by
  have td : materialProjectorStress d (placed f.chart) j =ᶠ[𝓝 f.chart.base.coords] fun z=>vecMulVec (poleDirector f j z) (poleDirector f j z):=
    (pole_director_germ pos inj f).mono fun z h=>h.2 j
  filter_upwards [td.eventuallyEq_nhds,(pole_director_two pos inj f j).eventually (by decide),pole_director_germ pos inj f] with z dyad reg hz
  exact pole_helicity_of_projector_germ dyad (reg.differentiableAt (by decide)) (by simpa using hz.1 j j)

/-- Local analyticity of the actual director helicity follows from its projector germ. -/
theorem pole_based_helicity_analytic {d} (pos : ∀ j,0<d j) (inj : Function.Injective d) (f : BasedFrame d) (j : Fin 3) :
    AnalyticAt ℝ (directorHelicity (poleDirector f j)) f.chart.base.coords := by
  apply AnalyticAt.congr _ (pole_based_projector_helicity_germ pos inj f j)
  exact Finset.univ.analyticAt_sum fun k _=>director_helicity_analytic (analyticAt_pi_iff.mpr fun a=>
    pole_projector_entries_analytic d j (pole_placed_analytic pos inj f) k a)

/-- Chartwise analyticity defines one analytic scalar on the whole positive-radius lift,
including all real angular sheets and both signs of height. -/
theorem pole_radius_helicity_analytic {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) :
    AnalyticOnNhd ℝ (poleRadiusHelicity g j) {x : V | 0<x 0} := by
  intro x px
  have coord (i : Fin 3) : AnalyticAt ℝ (fun z : V=>z i) x := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _
  have chart : AnalyticAt ℝ (fun z : V=>cyl (z 0) (z 1) (z 2)) x := by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    exacts [(coord 0).mul ((Real.contDiff_cos.contDiffAt (n:=ω)).analyticAt.comp (coord 1)),(coord 0).mul ((Real.contDiff_sin.contDiffAt (n:=ω)).analyticAt.comp (coord 1)),coord 2]
  have atx:=pole_based_helicity_analytic pos inj (g.frame (poleRadiusLabel x)) j
  rw [g.mark] at atx
  have mk : tubeLogPosition (poleRadiusLabel x)=cyl (x 0) (x 1) (x 2):=by simp [tubeLogPosition,poleRadiusLabel,Real.exp_log px]
  rw [mk] at atx
  exact (atx.comp (f:=fun z : V=>cyl (z 0) (z 1) (z 2)) chart).congr (pole_radius_helicity_germ g pos inj j x px).symm

/-- The fixed label that vanishes on the open tube vanishes at every positive-radius
mark. No pole, phase, symmetry, or dimension assumption is needed for propagation itself. -/
theorem pole_vanishing_propagates {d c q U w S e j} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (zero : PoleOpenTubeVanishing g e j) :
    ∀ x : V,0<x 0 → poleRadiusHelicity g j x=0 := by
  obtain ⟨a,pa,van⟩:=zero
  let o : V:=![a/2,0,Real.cos e]
  have in0 : 0<o 0:=by change 0<a/2;linarith
  have ina : o 0<a:=by change a/2<a;linarith
  have inz : |o 2-Real.cos e|<1/4:=by simp [o]
  have flat : poleRadiusHelicity g j =ᶠ[𝓝 o] fun _=>0 := by
    have cr : ContinuousAt (fun x : V=>x 0) o:=(continuous_apply _).continuousAt
    have cz : ContinuousAt (fun x : V=>|x 2-Real.cos e|) o:=((continuous_apply _).sub continuous_const).abs.continuousAt
    filter_upwards [cr.eventually (lt_mem_nhds in0),cr.eventually (gt_mem_nhds ina),cz.eventually (gt_mem_nhds inz)] with x h0 h1 hz
    exact (van x h0 h1 hz).1
  have identity:=(pole_radius_helicity_analytic g pos inj j).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v:=(0:ℝ))) (convex_halfSpace_gt (f:=fun y : V=>y 0) ⟨fun _ _=>rfl,fun _ _=>rfl⟩ 0).isPreconnected in0 flat
  exact fun _ hx=>identity hx
end
end Ericksen.Plane.Dilation
