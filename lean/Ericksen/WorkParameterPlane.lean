import Ericksen.CompleteAnalyticDependence
import Ericksen.CompletePrincipalLift
namespace Ericksen.OneTwist
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane.CylinderModes
noncomputable section

/-- A complete joint orbit through each prescribed work and speed pair. -/
theorem work_lift_orbit_exists {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) : ∃ f : ℝ → Vec 6 × V,f 0=x ∧ ∀ t,
    HasDerivAt f (workLiftField d γ r (f t)) t := by
  obtain ⟨U,B,hu,hb,h⟩:=complete_principal_work_lifts pos inj γ r x.1 x.2
  exact ⟨fun t=>(U t,B t),Prod.ext hu hb,fun t=>(h t).1.prodMk (h t).2.1⟩

/-- The normalized complete flow for one work/lift system. -/
def workLiftFlow {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ) (r : Fin 2)
    (p : ℝ × (Vec 6 × V)) := (work_lift_orbit_exists pos inj γ r p.2).choose p.1

/-- The chosen orbit starts at the given state. -/
theorem work_lift_flow_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (r : Fin 2) (x : Vec 6 × V) : workLiftFlow pos inj γ r (0,x)=x :=
  (work_lift_orbit_exists pos inj γ r x).choose_spec.1

/-- Every chosen orbit solves its unmodified polynomial equation everywhere. -/
theorem work_lift_flow_derivative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (r : Fin 2) (x : Vec 6 × V) (t : ℝ) : HasDerivAt (fun s=>workLiftFlow pos inj γ r (s,x))
    (workLiftField d γ r (workLiftFlow pos inj γ r (t,x))) t :=
  (work_lift_orbit_exists pos inj γ r x).choose_spec.2 t

/-- The chosen flow is jointly analytic in time and initial data globally. -/
theorem work_lift_flow_analytic {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (r : Fin 2) (p : ℝ × (Vec 6 × V)) : AnalyticAt ℝ (workLiftFlow pos inj γ r) p :=
  complete_flow_joint_analytic (work_lift_arc d γ r).some _ (work_lift_flow_zero pos inj γ r)
    (work_lift_flow_derivative pos inj γ r) p

/-- The ordered two-parameter extension uses the first flow for s, then
the second for t. Its definition is meaningful at every initial state. -/
def workParameterPlane {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (x : Vec 6 × V) (p : ℝ × ℝ) :=
  workLiftFlow pos inj γ 1 (p.2,workLiftFlow pos inj γ 0 (p.1,x))

/-- The two-parameter extension is analytic everywhere before imposing
the physical germ or any commutation requirement. -/
theorem work_parameter_plane_analytic {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (x : Vec 6 × V) (p : ℝ × ℝ) : AnalyticAt ℝ (workParameterPlane pos inj γ x) p :=
  (work_lift_flow_analytic pos inj γ 1 _).comp (analyticAt_snd.prod
    ((work_lift_flow_analytic pos inj γ 0 _).comp (analyticAt_fst.prod analyticAt_const)))

/-- Both coordinate clock equations on a parameter surface at a point. -/
def workPlaneLaw (d : V) (γ : ℝ) (W : ℝ × ℝ → Vec 6 × V) (p : ℝ × ℝ) : Prop :=
  HasDerivAt (fun s=>W (s,p.2)) (workLiftField d γ 0 (W p)) p.1 ∧
    HasDerivAt (fun t=>W (p.1,t)) (workLiftField d γ 1 (W p)) p.2

/-- Successive increments agree on a real neighborhood with any local
surface satisfying both equations. Only uniqueness on two ordinary real
intervals is used. The initial surface need not be analytic. -/
theorem work_parameter_matches_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (W : ℝ × ℝ → Vec 6 × V) (law : ∀ᶠ p in 𝓝 0,workPlaneLaw d γ W p) :
    workParameterPlane pos inj γ (W 0) =ᶠ[𝓝 0] W := by
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp law
  have zero := mem_ball_self (x:=(0:ℝ)) hr
  have box (s t : ℝ) (hs : s∈ball 0 r) (ht : t∈ball 0 r) : workPlaneLaw d γ W (s,t) :=
    sub (show (s,t)∈ball (0:ℝ×ℝ) r by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨hs,ht⟩)
  have reg (i : Fin 2) : ContDiff ℝ 1 (workLiftField d γ i) := (work_lift_field_smooth d γ i).of_le (by decide)
  have start (s : ℝ) (hs : s∈ball 0 r) : workLiftFlow pos inj γ 0 (s,W 0)=W (s,0) :=
    connected_ode_agreement (g:=fun v=>W (v,0)) (reg 0) isOpen_ball (convex_ball ..).isPreconnected zero
      (work_lift_flow_zero pos inj γ 0 _) (fun t _=>work_lift_flow_derivative pos inj γ 0 _ t)
      (fun t ht=>(box t 0 ht zero).1) hs
  filter_upwards [ball_mem_nhds (0:ℝ×ℝ) hr] with p hp
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  exact connected_ode_agreement (g:=fun v=>W (p.1,v)) (reg 1) isOpen_ball (convex_ball ..).isPreconnected zero
    ((work_lift_flow_zero pos inj γ 1 _).trans (start p.1 hp.1))
    (fun t _=>work_lift_flow_derivative pos inj γ 1 _ t) (fun t ht=>(box p.1 t hp.1 ht).2) hp.2
end
end Ericksen.OneTwist
