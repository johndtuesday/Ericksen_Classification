import Ericksen.ClockLocalFlow
namespace Ericksen.Variable
open Set Metric Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Repeated
open scoped ContDiff NNReal
noncomputable section

/-- For any finite order, a Cartesian field germ has a compactly supported representative of that order,
equal to it on a neighborhood of the specified point. -/
theorem finite_cartesian_field_cutoff (k : ℕ) {b : V → V} {x : V} (s : ContDiffAt ℝ k b x) :
    ∃ f : V → V, ContDiff ℝ k f ∧ HasCompactSupport f ∧ f =ᶠ[𝓝 x] b := by
  obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp (s.eventually (by simp))
  let bump : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let f := fun y=>bump y • b y
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun y=>?_ ),bump.hasCompactSupport.smul_right,?_⟩
  · by_cases hy : y ∈ ball x r
    · exact bump.contDiff.contDiffAt.smul (h hy)
    · have sep : r/2 < dist y x := by have e:=not_lt.mp (fun k=>hy (mem_ball.mpr k));linarith
      have law : f =ᶠ[𝓝 y] fun _=>0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds sep)] with z hz
        change bump z • b z = 0
        rw [bump.zero_of_le_dist (show bump.rOut ≤ dist z x from hz.le),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq law
  · filter_upwards [bump.eventuallyEq_one_of_mem_ball (mem_ball_self bump.rIn_pos)] with y hy
    simp [f,show bump y=1 from hy]

/-- The same signed-time Picard trajectories for a smooth field germ are jointly
smooth at the marked initial condition. Each finite-order cutoff may have
its own neighborhood; uniform convergence of the rescaled paths identifies
its integral equation with the original one on that neighborhood. -/
theorem smooth_cartesian_flow {b : V → V} {x : V} (s : ContDiffAt ℝ ∞ b x) :
    ∃ Φ : ℝ×V→V, ContDiffAt ℝ ∞ Φ (0,x) ∧ (∀ y, Φ (0,y)=y) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),x), HasDerivAt (fun t=>Φ (t,z.2)) (b (Φ z)) z.1 := by
  obtain ⟨f,sf,cpt,germ⟩:=clock_field_cutoff (contDiffAt_infty.mp s 3)
  obtain ⟨G,C,data⟩:=clock_picard_curves sf cpt
  let F : C(V,V) := ⟨f,sf.continuous⟩
  let arc (z : ℝ×V) := clockArc G (fun y=>(data y).1) z.1 z.2
  let Φ (z : ℝ×V) := G z.2 z.1
  have small : ∀ᶠ z : ℝ×V in 𝓝 (0,x), |z.1|<1 :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by simp)
  have limit : Tendsto arc (𝓝 ((0:ℝ),x)) (𝓝 (constantArc x)) :=
    clock_arc_limit _ (fun y t h=>((data y).2.2 t h).2) x
  have smooth : ContDiffAt ℝ ∞ Φ (0,x) := by
    apply contDiffAt_infty.mpr
    intro n
    let k := n+1
    obtain ⟨g,sg,_,agrees⟩:=finite_cartesian_field_cutoff k (contDiffAt_infty.mp s k)
    let Fk : C(V,V) := ⟨g,sg.continuous⟩
    let P (p : Arc V) := volterra (Fk.comp p)
    have sr : ContDiff ℝ k P := volterra.contDiff.comp (finite_path_substitution k g sg)
    obtain ⟨H,hs,law⟩:=finite_path_resolvent (k:=k) P (Nat.succ_pos n) sr (constantArc x)
    let param (z : ℝ×V) := (z.1,constantArc z.2)
    have par : ContDiff ℝ k param := contDiff_fst.prodMk ((constantArc : V →L[ℝ] Arc V).contDiff.comp contDiff_snd)
    let last : UnitTime := ⟨1,by simp⟩
    let eval : Arc V →L[ℝ] V := ContinuousMap.evalCLM ℝ last
    have ans : ContDiffAt ℝ k (fun z : ℝ×V=>eval (H (param z))) (0,x) :=
      eval.contDiff.contDiffAt.comp (0,x) (hs.comp (f:=param) (0,x) par.contDiffAt)
    have tend := continuous_fst.continuousAt.prodMk_nhds limit
    obtain ⟨r,hr,inside⟩:=Metric.mem_nhds_iff.mp (germ.trans agrees.symm)
    apply (ans.of_le (by exact_mod_cast Nat.le_succ n)).congr_of_eventuallyEq
    filter_upwards [small,tend law,limit (Metric.ball_mem_nhds _ hr)] with z ht hz ha
    have same : F.comp (arc z)=Fk.comp (arc z) := by
      ext u j
      exact congrFun (inside (Metric.mem_ball.mpr ((ContinuousMap.dist_apply_le_dist u).trans_lt (Metric.mem_ball.mp ha)))) j
    have eq:=clock_arc_integral (fun y=>(data y).1) (fun y=>(data y).2.1) F (fun y t h=>((data y).2.2 t h).1) ht z.2
    change arc z=constantArc z.2+z.1 • volterra (F.comp (arc z)) at eq
    rw [same] at eq
    have sub : arc z-z.1 • P (arc z)=constantArc z.2 := sub_eq_iff_eq_add.mpr eq
    change H (z.1,arc z-z.1 • P (arc z))=arc z at hz
    rw [sub] at hz
    change Φ z=eval (H (z.1,constantArc z.2))
    rw [hz]
    change G z.2 z.1=G z.2 (z.1*1)
    simp
  have zero (y : V) : Φ (0,y)=y := (data y).2.1
  refine ⟨Φ,smooth,zero,?_⟩
  have lim : Tendsto Φ (𝓝 (0,x)) (𝓝 x) := by simpa only [zero] using smooth.continuousAt.tendsto
  filter_upwards [small,lim germ] with z ht hz
  rw [←hz]
  exact ((data z.2).2.2 z.1 ht).1

end
end Ericksen.Variable
