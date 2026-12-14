import Ericksen.WorkLiftedField
namespace Ericksen.OneTwist
open Set Filter Topology Metric Ericksen.Frame Ericksen.Plane.CylinderModes
open scoped ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized all-time solution of an analytic field obeys the group
law for all signed clock increments, by uniqueness on the real line. -/
theorem complete_time_add {F : E → E} (reg : ContDiff ℝ 1 F) (P : ℝ × E → E)
    (base : ∀ x,P (0,x)=x) (sol : ∀ x t,HasDerivAt (fun s=>P (s,x)) (F (P (t,x))) t)
    (a b : ℝ) (x : E) : P (a+b,x)=P (a,P (b,x)) := by
  have shift (s : ℝ) : HasDerivAt (fun v=>P (v+b,x)) (F (P (s+b,x))) s := by
    simpa using (sol x (s+b)).scomp s ((hasDerivAt_id s).add_const b)
  exact connected_ode_agreement reg isOpen_univ isPreconnected_univ (s:=0) (mem_univ _)
    (f:=fun v=>P (v+b,x)) (g:=fun v=>P (v,P (b,x))) (by simp [base]) (fun t _=>shift t)
    (fun t _=>sol _ t) (mem_univ a)

/-- Analyticity in time at every point of an actual complete trajectory,
obtained from the analytic solution germ at its current state. -/
theorem complete_time_analytic [CompleteSpace E] {F : E → E} (lift : AnalyticArcLift F) (P : ℝ × E → E)
    (base : ∀ x,P (0,x)=x) (sol : ∀ x t,HasDerivAt (fun s=>P (s,x)) (F (P (t,x))) t)
    (x : E) (b : ℝ) : AnalyticAt ℝ (fun s=>P (s,x)) b := by
  let y:=P (b,x)
  obtain ⟨L,an,germs⟩:=analytic_axial_endpoint lift y
  have h:=germs.self_of_nhds (fun t=>P (t,y)) (base y) (Eventually.of_forall (sol y))
  have time : AnalyticAt ℝ (fun t=>P (t,y)) 0 :=
    (an.comp (f:=fun t : ℝ=>(t,y)) (analyticAt_id.prod analyticAt_const)).congr h
  have reg : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun z=>(analytic_of_arc_lift lift z).contDiffAt
  have localTime : AnalyticAt ℝ (fun t=>P (t,y)) (b-b) := by rwa [sub_self]
  apply (localTime.comp (f:=fun t : ℝ=>t-b) (analyticAt_id.sub analyticAt_const)).congr
  exact Eventually.of_forall fun t=>by simpa [y] using (complete_time_add reg P base sol (t-b) b x).symm

/-- A single joint analytic germ represents the complete flow near (0,x).
The identity theorem in time upgrades individual solution germs to one
time interval for all initial states in a neighborhood. -/
theorem complete_flow_analytic_at_zero [CompleteSpace E] {F : E → E} (lift : AnalyticArcLift F) (P : ℝ × E → E)
    (base : ∀ x,P (0,x)=x) (sol : ∀ x t,HasDerivAt (fun s=>P (s,x)) (F (P (t,x))) t)
    (x : E) : AnalyticAt ℝ P (0,x) := by
  obtain ⟨L,an,germs⟩:=analytic_axial_endpoint lift x
  obtain ⟨r,hr,inside⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
  have box {s : ℝ} {z : E} (hs : s∈ball 0 r) (hz : z∈ball x r) : AnalyticAt ℝ L (s,z) :=
    inside (show (s,z)∈ball ((0:ℝ),x) r by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨hs,hz⟩)
  apply an.congr
  have time : ∀ᶠ p : ℝ × E in 𝓝 (0,x),p.1∈ball 0 r :=
    continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have state : ∀ᶠ p : ℝ × E in 𝓝 (0,x),p.2∈ball x r :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  filter_upwards [time,state,continuous_snd.continuousAt.preimage_mem_nhds germs] with p ht hz germ
  have left : AnalyticOnNhd ℝ (fun t=>L (t,p.2)) (ball 0 r) := fun t h=>
    (box h hz).comp (f:=fun t : ℝ=>(t,p.2)) (analyticAt_id.prod analyticAt_const)
  exact left.eqOn_of_preconnected_of_eventuallyEq (fun t _=>complete_time_analytic lift P base sol p.2 t)
    (convex_ball ..).isPreconnected (mem_ball_self hr) (germ _ (base p.2) (Eventually.of_forall (sol p.2))) ht
end
end Ericksen.OneTwist
