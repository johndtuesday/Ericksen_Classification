import Ericksen.PoleCompactDiagonal

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Locally compact sets of realized initial states give one analytic tensor on
the full three-dimensional label space. One ordinary subsequence converges with
all ordered label derivatives on every compact set. The coordinate map may be a
covering map, and the finite observations need agree with local rulers only as germs. -/
theorem lifted_pole_smooth_limit (d : V) (A : RulerData→(Fin 3→V)) (ana : AnalyticOnNhd ℝ A univ)
    (p : V→V) (ap : AnalyticOnNhd ℝ p univ) (T : ℕ→V→(Fin 3→V)) (atn : ∀ n,AnalyticOnNhd ℝ (T n) univ)
    (actual : ∀ x : V,∃ K : Set RulerData,IsCompact K ∧ ∀ᶠ n in atTop,∃ S : V→RulerData,S 0∈K ∧
      (∀ᶠ v in 𝓝 (0:V),spatialLaw (cartesianRate d) S v) ∧ T n =ᶠ[𝓝 x] fun y=>A (S (p y-p x))) :
    ∃ (L : V→(Fin 3→V)) (φ : ℕ→ℕ),AnalyticOnNhd ℝ L univ ∧ StrictMono φ ∧
      ∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n=>poleTensorWord w (T (φ n))) (poleTensorWord w L) atTop K := by
  classical
  let F:Filter ℕ:=bracketZoomFilter
  let L:=fun x=>limUnder F (fun n=>T n x)
  have patch (x : V) : ∃ r>0,AnalyticAt ℝ L x ∧ ∀ w,TendstoUniformlyOn
      (fun n=>poleTensorWord w (T n)) (poleTensorWord w L) F (closedBall x (r/2)):=by
    obtain ⟨K,ck,supply⟩:=actual x
    let good (n : ℕ) (S : V→RulerData):=S 0∈K ∧
      (∀ᶠ v in 𝓝 (0:V),spatialLaw (cartesianRate d) S v) ∧ T n =ᶠ[𝓝 x] fun y=>A (S (p y-p x))
    let S (n : ℕ) : V→RulerData:=if h : ∃ s,good n s then h.choose else fun _=>0
    have ok : ∀ᶠ n in atTop,good n (S n):=supply.mono fun n hn=>by
      have hg : ∃ s,good n s:=hn
      dsimp only [S];rw [dif_pos hg];exact hg.choose_spec
    let a:=fun n=>S n 0
    obtain ⟨b,hb,cv⟩:=bracket_zoom_cluster K ck a (ok.mono fun _ h=>h.1)
    obtain ⟨R,pR,charts⟩:=uniform_joint_ruler_charts d ck
    obtain ⟨H,fam⟩:=charts b hb
    obtain ⟨η,pη,param⟩:=Metric.mem_nhds_iff.mp fam
    let Vx:=fun y=>p y-p x
    have ax (y) : AnalyticAt ℝ Vx y:=(ap y trivial).sub analyticAt_const
    have cvx : Tendsto Vx (𝓝 x) (𝓝 0):=by simpa only [Vx,sub_self] using (ax x).continuousAt.tendsto
    obtain ⟨r,pr,range⟩:=Metric.mem_nhds_iff.mp (cvx.eventually (ball_mem_nhds _ pR))
    let J:=fun z : V×RulerData=>A (H (Vx z.1,z.2))
    have joint {y : V} {c : RulerData} (hy : y∈ball x r) (hc : c∈ball b η) : AnalyticAt ℝ J (y,c):=
      (ana _ trivial).comp (((param hc).1 _ (range hy)).comp (f:=fun z : V×RulerData=>(Vx z.1,z.2))
        (((ax y).comp (f:=Prod.fst) (analyticAt_fst (p:=(y,c)))).prod analyticAt_snd))
    have slice {y : V} {c : RulerData} (hy : y∈ball x r) (hc : c∈ball b η) :
        AnalyticAt ℝ (fun v=>J (v,c)) y:=(joint hy hc).comp (f:=fun v : V=>(v,c)) (analyticAt_id.prod analyticAt_const)
    have eq : ∀ᶠ n in F,EqOn (T n) (fun y=>J (y,a n)) (ball x r):=by
      filter_upwards [(Ultrafilter.of_le atTop) ok,cv.eventually (ball_mem_nhds b pη)] with n rep hn
      have germ:=(param hn).2 (S n) rfl rep.2.1
      apply (atn n).mono (subset_univ _) |>.eqOn_of_preconnected_of_eventuallyEq (fun _ hy=>slice hy hn)
        (convex_ball _ _).isPreconnected (mem_ball_self pr)
      filter_upwards [rep.2.2,cvx.eventually germ] with y hy he
      exact hy.trans (congrArg A he.symm)
    have loc : EqOn L (fun y=>J (y,b)) (ball x r):=by
      intro y hy
      have c:=(joint hy (mem_ball_self pη)).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds cv)
      exact (c.congr' (eq.mono fun n hn=>(hn hy).symm)).limUnder_eq
    refine ⟨r,pr,(slice (mem_ball_self pr) (mem_ball_self pη)).congr (loc.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self pr))).symm,?_⟩
    intro w
    let P:=fun z : V×RulerData=>poleTensorWord w (fun v=>J (v,z.2)) z.1
    have sub : closedBall x (r/2)⊆ball x r:=closedBall_subset_ball (half_lt_self pr)
    have pars : closedBall b (η/2)⊆ball b η:=closedBall_subset_ball (half_lt_self pη)
    have cont : ContinuousOn P (closedBall x (r/2) ×ˢ closedBall b (η/2)):=by
      rintro ⟨y,c⟩ hy
      exact (pole_tensor_word_joint J w (joint (sub hy.1) (pars hy.2))).continuousAt.continuousWithinAt
    have unif:=pole_uniform_slices F P (isCompact_closedBall x (r/2)) (half_pos pη) cont cv
    rw [Metric.tendstoUniformlyOn_iff] at unif ⊢
    intro ε pe
    filter_upwards [eq,unif ε pe] with n hn hu y hy
    have nh:=isOpen_ball.mem_nhds (sub hy)
    rw [(pole_tensor_word_congr (hn.eventuallyEq_of_mem nh) w).self_of_nhds,
        (pole_tensor_word_congr (loc.eventuallyEq_of_mem nh) w).self_of_nhds]
    exact hu y hy
  have conv (w) : TendstoLocallyUniformlyOn (fun n=>poleTensorWord w (T n)) (poleTensorWord w L) F univ:=by
    rw [Metric.tendstoLocallyUniformlyOn_iff];intro ε pe x _
    obtain ⟨r,pr,_,hun⟩:=patch x
    exact ⟨closedBall x (r/2),mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos pr)),Metric.tendstoUniformlyOn_iff.mp (hun w) ε pe⟩
  obtain ⟨φ,mono,allK⟩:=pole_smooth_subsequence T L conv
  exact ⟨L,φ,fun x _=>(patch x).choose_spec.2.1,mono,allK⟩

end
end Ericksen.Plane.Dilation
