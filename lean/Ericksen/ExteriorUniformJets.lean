import Ericksen.CompactRulerCharts

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility

/-- For initial readings in a fixed compact set, one positive radius works
for every sequence of solution germs. A single subsequence converges
uniformly for every ordered Cartesian derivative on that ball. -/
theorem banded_ruler_jet_limit (d : V) {K : Set RulerData} (comp : IsCompact K) :
    ∃ ρ>0,∀ S : ℕ → V → RulerData,(∀ n,S n 0∈K) →
      (∀ n,∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) (S n) x) →
      ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ T : V → RulerData,T 0∈K ∧
        RulerJetLimit d ρ (fun n=>S (φ n)) T := by
  obtain ⟨r,pr,charts⟩:=uniform_joint_ruler_charts d comp
  refine ⟨r/2,half_pos pr,?_⟩
  intro S mem germs
  obtain ⟨b,hb,ψ,mono,lim⟩:=comp.tendsto_subseq mem
  obtain ⟨H,near⟩:=charts b hb
  obtain ⟨δ,pδ,param⟩:=Metric.mem_nhds_iff.mp near
  have ev:=lim.eventually (ball_mem_nhds b (half_pos pδ))
  obtain ⟨N,hN⟩:=eventually_atTop.mp ev
  let φ:=fun n:ℕ=>ψ (n+N)
  have shift : StrictMono (fun n:ℕ=>n+N):=fun _ _ h=>Nat.add_lt_add_right h _
  let a:=fun n=>S (φ n) 0
  have cv : Tendsto a atTop (𝓝 b):=lim.comp shift.tendsto_atTop
  have inside (n) : a n∈closedBall b (δ/2):=ball_subset_closedBall (hN _ (Nat.le_add_left ..))
  let X:=closedBall (0:V) (r/2)
  let D:=closedBall b (δ/2)
  have space (x) (hx:x∈X) : x∈ball (0:V) r:=(mem_closedBall.mp hx).trans_lt (half_lt_self pr)
  have data (c) (hc:c∈D) := param (show c∈ball b δ from (mem_closedBall.mp hc).trans_lt (half_lt_self pδ))
  have co : ContinuousOn H (X ×ˢ D):=fun z hz=>((data z.2 hz.2).1 z.1 (space _ hz.1)).continuousAt.continuousWithinAt
  have cp : IsCompact X:=isCompact_closedBall _ _
  obtain ⟨M,bound⟩:=(cp.prod (isCompact_closedBall b (δ/2))).exists_bound_of_continuousOn co
  have hbb : b∈D:=mem_closedBall_self (half_pos pδ).le
  let F:=fun n (x:V)=>H (x,a n)
  let T:=fun x:V=>H (x,b)
  have slice (c) (hc:c∈D) : AnalyticOnNhd ℝ (fun x:V=>H (x,c)) (ball 0 (r/2)):=by
    intro x hx
    exact ((data c hc).1 x (space x (ball_subset_closedBall hx))).comp (f:=fun y:V=>(y,c)) (analyticAt_id.prod analyticAt_const)
  have eq (n) : F n=ᶠ[𝓝 (0:V)] S (φ n):=(data _ (inside n)).2 _ rfl (germs _)
  have laws (n) : ∀ x∈ball 0 (r/2),spatialLaw (cartesianRate d) (F n) x:=by
    apply analytic_spatialLaw (S:=F n) (slice _ (inside n)) (convex_ball _ _).isPreconnected (mem_ball_self (half_pos pr))
    filter_upwards [eventually_eventually_nhds.mpr (eq n),germs (φ n)] with x same h
    change F n=ᶠ[𝓝 x] S (φ n) at same
    exact ⟨h.1.congr_of_eventuallyEq same,fun i=>by rw [same.fderiv_eq,same.self_of_nhds]; exact h.2 i⟩
  have uc : TendstoUniformlyOn F T atTop (ball 0 (r/2)):=
    (uniform_parameter_slices cp (half_pos pδ) co cv).mono ball_subset_closedBall
  have at0 : T 0=b:=tendsto_nhds_unique (uc.tendsto_at (mem_ball_self (half_pos pr)))
    (cv.congr (fun n=>(eq n).self_of_nhds.symm))
  obtain ⟨law,jets⟩:=smooth_ruler_limit isOpen_ball uc
    (fun n x hx=>bound (x,a n) ⟨ball_subset_closedBall hx,inside n⟩)
    (fun x hx=>bound (x,b) ⟨ball_subset_closedBall hx,hbb⟩) laws
  exact ⟨φ,mono.comp shift,T,at0 ▸ hb,slice _ hbb,law,F,fun n=>⟨slice _ (inside n),eq n,laws n⟩,jets⟩

/-- At a fixed positive simple spectrum with isolated brackets, a bound on
radius times the physical bracket norm supplies a uniform Cartesian jet ball
and an actual analytic incompressible limit chart with its own measured state. -/
theorem physical_radius_jet_limit {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {M : ℝ} (hm : 0≤M) :
    ∃ ρ>0,∀ (g : ℕ → BasedFrame d) (δ : ℕ → ℝ), (∀ n,0<δ n) →
      (∀ n,δ n*‖brackets (g n).state‖≤M) →
      ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ T : V → RulerData,T 0∈boundedBasedData d M ∧
        RulerJetLimit d ρ (fun n=>radiusRulers (g (φ n)) (δ (φ n))) T ∧
        ∃ f : BasedFrame d,f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=(T 0).1 ∧
          inverseCoord f.chart=inverseProjection ∘ T ∧ f.axes=stateAxes d ∘ T ∧
          AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  obtain ⟨ρ,pr,extract⟩:=banded_ruler_jet_limit d (compact_boundedBasedData d iso hm)
  refine ⟨ρ,pr,?_⟩
  intro g δ pd bound
  have mark (n) := radius_ruler_mark (g n) (pd n) pos inj
  have mem (n) : radiusRulers (g n) (δ n) 0∈boundedBasedData d M:=by
    have h:=(mark n).2.1
    refine ⟨⟨h.1.1,?_⟩,h.2⟩
    rw [(mark n).1,(block_dilation ..).1,norm_smul,Real.norm_of_nonneg (pd n).le]
    exact bound n
  obtain ⟨φ,mono,T,init,jets⟩:=extract _ mem (fun n=>(mark n).2.2)
  have germs (n):=(mark (φ n)).2.2
  have pass:=jets.pass pr
  have fits:=radius_constraints_at_limit pos inj (g ∘ φ) (fun n=>pd (φ n)) pass
  have finite (n):=radius_ruler_pressures (g (φ n)) (pd (φ n)) pos inj
  have zero : (0:V)∈ball 0 ρ:=mem_ball_self pr
  obtain ⟨p,pp⟩:=pressure_at_ruler_limit germs jets.analytic jets.law pass
    (fun i j=>(strain_entries_analytic d i j).1) (fun n=>let ⟨p,_,hp,_⟩:=finite n; ⟨p,hp⟩) zero
  obtain ⟨q,qq⟩:=pressure_at_ruler_limit germs jets.analytic jets.law pass
    (B:=fun X=>(stateStrain d X).adjugate) (fun i j=>(strain_entries_analytic d i j).2)
    (fun n=>let ⟨_,q,_,hq⟩:=finite n; ⟨q,hq⟩) zero
  obtain ⟨f,at0,base,inv,axes,state,reg⟩:=chart_of_rotation_rulers pos pr jets.analytic jets.law fits ⟨p,q,pp,qq⟩
  exact ⟨φ,mono,T,init,jets,f,at0,base.trans init.2.2.2,state,inv,axes,reg⟩

end
end Ericksen.Plane.ScrewExterior
