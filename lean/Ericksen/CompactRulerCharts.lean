import Ericksen.RadiusPressureLimits
import Ericksen.RealizedRotationClosure

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian

/-- A jointly analytic representative on a common Cartesian ball for all
genuine solution germs with initial data sufficiently near a given value. -/
def JointRulerChart (d : V) (r : ℝ) (b : RulerData) : Prop :=
  ∃ H : V × RulerData → RulerData,∀ᶠ a in 𝓝 b,
    (∀ x∈ball (0:V) r,AnalyticAt ℝ H (x,a)) ∧
    ∀ S : V → RulerData,S 0=a → (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate d) S y) →
      (fun x=>H (x,a))=ᶠ[𝓝 (0:V)] S

theorem joint_chart_shorten {d : V} {r s : ℝ} {b : RulerData} (h : JointRulerChart d r b)
    (le : s≤r) : JointRulerChart d s b := by
  obtain ⟨H,near⟩:=h
  exact ⟨H,near.mono fun _ k=>⟨fun x hx=>k.1 x (ball_subset_ball le hx),k.2⟩⟩

/-- The Cartesian radius can be chosen before the initial datum within a
compact set, before the sequence and before its subsequence. -/
theorem uniform_joint_ruler_charts (d : V) {K : Set RulerData} (comp : IsCompact K) :
    ∃ r>0,∀ b∈K,JointRulerChart d r b := by
  apply comp.induction_on (p:=fun D=>∃ r>0,∀ b∈D,JointRulerChart d r b)
  · exact ⟨1,one_pos,fun _ h=>h.elim⟩
  · rintro S T sub ⟨r,pr,p⟩; exact ⟨r,pr,fun x hx=>p x (sub hx)⟩
  · rintro S T ⟨r,pr,c⟩ ⟨s,ps,e⟩
    refine ⟨min r s,lt_min pr ps,?_⟩
    intro b hb
    rcases hb with h|h
    · exact joint_chart_shorten (c b h) (min_le_left ..)
    · exact joint_chart_shorten (e b h) (min_le_right ..)
  · intro b _
    obtain ⟨H,r,pr,near⟩:=analytic_endpoint_patch (cartesianRate d) (cartesianArcLift d) b
    obtain ⟨U,hu,all_⟩:=(eventually_eventually_nhds.mpr near).exists_mem
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,r,pr,fun a ha=>⟨H,all_ a ha⟩⟩

set_option maxHeartbeats 600000 in
/-- Nearby parameter slices of a jointly continuous function converge
uniformly in the spatial variable on any fixed compact set. -/
theorem uniform_parameter_slices {H : V × RulerData → RulerData} {K : Set V} (ck : IsCompact K)
    {a : ℕ → RulerData} {b : RulerData} {δ : ℝ} (pδ : 0<δ)
    (co : ContinuousOn H (K ×ˢ closedBall b δ)) (cv : Tendsto a atTop (𝓝 b)) :
    TendstoUniformlyOn (fun n x=>H (x,a n)) (fun x=>H (x,b)) atTop K := by
  have uc:=(ck.prod (isCompact_closedBall b δ)).uniformContinuousOn_of_continuous co
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε pe
  obtain ⟨η,pη,test⟩:=Metric.uniformContinuousOn_iff.mp uc ε pe
  filter_upwards [cv.eventually (ball_mem_nhds b (lt_min pδ pη))] with n hn x hx
  have near := lt_min_iff.mp (mem_ball.mp hn)
  apply test (x,b) ⟨hx,mem_closedBall_self pδ.le⟩ (x,a n) ⟨hx,mem_closedBall.mpr near.1.le⟩
  change max (dist x x) (dist b (a n)) < η
  rw [dist_self,max_eq_right dist_nonneg,dist_comm]; exact near.2

/-- Uniform convergence of all ordered jets on a fixed smaller ball, with an
analytic limit. The finite representatives solve the Cartesian equations on
that ball and agree with their own original germs. -/
structure RulerJetLimit (d : V) (r : ℝ) (S : ℕ → V → RulerData) (T : V → RulerData) : Prop where
  analytic : AnalyticOnNhd ℝ T (ball 0 r)
  law : ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x
  representatives : ∃ F : ℕ → V → RulerData,
    (∀ n,AnalyticOnNhd ℝ (F n) (ball 0 r) ∧ F n=ᶠ[𝓝 (0:V)] S n ∧
      ∀ x∈ball 0 r,spatialLaw (cartesianRate d) (F n) x) ∧
    ∀ w,TendstoUniformlyOn (fun n=>cartesianWord w (F n)) (cartesianWord w T) atTop (ball 0 r)

/-- All analytic scalar identities shared by the finite germs pass throughout
the fixed limit ball. -/
theorem RulerJetLimit.pass {d : V} {r : ℝ} {S : ℕ → V → RulerData} {T : V → RulerData}
    (h : RulerJetLimit d r S T) (pr : 0<r) (p : RulerData → ℝ) (k : ℝ) (reg : AnalyticOnNhd ℝ p univ)
    (finite : ∀ n,∀ᶠ x in 𝓝 (0:V),p (S n x)=k) : ∀ x∈ball 0 r,p (T x)=k := by
  obtain ⟨F,charts,allJets⟩:=h.representatives
  have cv : TendstoUniformlyOn F T atTop (ball 0 r):=allJets []
  intro x hx
  apply tendsto_nhds_unique ((reg _ trivial).continuousAt.tendsto.comp (cv.tendsto_at hx))
    (tendsto_const_nhds.congr ?_)
  intro n
  symm
  apply (reg.comp (charts n).1 (mapsTo_univ _ _)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v:=k)) (convex_ball _ _).isPreconnected (mem_ball_self pr) _ hx
  filter_upwards [(charts n).2.1,finite n] with y hy eq
  exact (congrArg p hy).trans eq

end
end Ericksen.Plane.ScrewExterior
