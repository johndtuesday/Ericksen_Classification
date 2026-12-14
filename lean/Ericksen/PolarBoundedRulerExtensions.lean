import Ericksen.MarkedPolarShellControl

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A bounded analytic solution on a fixed Cartesian ball representing a
given measured ruler germ, including the differential law throughout the ball. -/
def PoleRulerExtension (d : V) (r B : ℝ) (X : V→RulerData) : Prop :=
  ∃ A : V→RulerData,A =ᶠ[𝓝 0] X ∧ AnalyticOnNhd ℝ A (ball 0 r) ∧
    ∀ y∈ball 0 r,‖A y‖≤B ∧ spatialLaw (cartesianRate d) A y

/-- A representative remains valid on a smaller ball with a larger bound. -/
theorem pole_ruler_extension_mono {d r B X} (h : PoleRulerExtension d r B X) {s C : ℝ}
    (sm : s≤r) (bd : B≤C) : PoleRulerExtension d s C X := by
  obtain ⟨A,eq,reg,law⟩:=h;let sub:=ball_subset_ball (x:=(0:V)) sm
  exact ⟨A,eq,reg.mono sub,fun y hy=>⟨(law y (sub hy)).1.trans bd,(law y (sub hy)).2⟩⟩

/-- For a compact set of initial data one radius and one size bound
suffice for all genuine analytic ruler extensions, even when the initial
brackets vanish. No subsequence or choice of eigenframe continuity is needed. -/
theorem pole_compact_ruler_extensions (d : V) (K : Set RulerData) (ck : IsCompact K) :
    ∃ r>0,∃ B : ℝ,0≤B ∧ ∀ X : V→RulerData,X 0∈K →
      (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate d) X y) → PoleRulerExtension d r B X := by
  apply ck.induction_on (p:=fun T=>∃ r>0,∃ B : ℝ,0≤B ∧ ∀ X : V→RulerData,X 0∈T → (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate d) X y) → PoleRulerExtension d r B X)
  · exact ⟨1,one_pos,0,le_rfl,fun X hx=>hx.elim⟩
  · rintro A C sub ⟨r,pr,B,pb,good⟩;exact ⟨r,pr,B,pb,fun X hx=>good X (sub hx)⟩
  · rintro A C ⟨r,pr,B,pb,first⟩ ⟨s,ps,D,_,sec⟩
    refine ⟨min r s,lt_min pr ps,max B D,pb.trans (le_max_left ..),?_⟩
    intro X hx law;rcases hx with h|h
    · exact pole_ruler_extension_mono (first X h law) (min_le_left ..) (le_max_left ..)
    · exact pole_ruler_extension_mono (sec X h law) (min_le_right ..) (le_max_right ..)
  · intro b _
    obtain ⟨H,r,pr,near⟩:=analytic_endpoint_patch (cartesianRate d) (cartesianArcLift d) b
    have ct:=(near.self_of_nhds.1 0 (mem_ball_self pr)).continuousAt.norm
    have sm : ∀ᶠ z in 𝓝 ((0:V),b),‖H z‖<‖H (0,b)‖+1:=
      ct.eventually_lt_const (by linarith)
    obtain ⟨s,ps,bound⟩:=Metric.mem_nhds_iff.mp sm
    obtain ⟨A,ha,ok⟩:=(near.and (ball_mem_nhds b ps)).exists_mem
    refine ⟨A,mem_nhdsWithin_of_mem_nhds ha,min r s,lt_min pr ps,‖H (0,b)‖+1,by positivity,?_⟩
    intro X hx law
    obtain ⟨info,close⟩:=ok (X 0) hx
    let f:=fun v : V=>H (v,X 0)
    have eq : f =ᶠ[𝓝 0] X:=info.2 X rfl law
    have an : AnalyticOnNhd ℝ f (ball 0 (min r s)):=fun y hy=>(info.1 y (ball_subset_ball (min_le_left ..) hy)).comp
      (f:=fun z : V=>(z,X 0)) (analyticAt_id.prod analyticAt_const)
    have full:=analytic_spatialLaw an (convex_ball _ _).isPreconnected (mem_ball_self (lt_min pr ps)) (by
      filter_upwards [eq.eventuallyEq_nhds,law] with y ey ly
      exact ⟨ly.1.congr_of_eventuallyEq ey,fun i=>by rw [ey.fderiv_eq,ey.self_of_nhds];exact ly.2 i⟩)
    refine ⟨f,eq,an,fun y hy=>⟨?_,full y hy⟩⟩
    apply le_of_lt;apply bound
    rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨(mem_ball.mp hy).trans_le (min_le_right ..),close⟩

end
end Ericksen.Plane.Dilation
