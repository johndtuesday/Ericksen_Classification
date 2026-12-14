import Ericksen.ExhaustingBracketBalls

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- One fixed refinement of the sequence filter selects simultaneous limits at
every source point. It preserves every ordinary sequential limit. -/
def bracketZoomFilter : Ultrafilter ℕ := Ultrafilter.of atTop

/-- A finite-dimensional compact family of based data yields a limiting initial
state along the same filter at any chosen point. Eventual membership is sufficient. -/
theorem bracket_zoom_cluster {E : Type*} [TopologicalSpace E] (K : Set E) (compact : IsCompact K) (s : ℕ→E)
    (bounded : ∀ᶠ n in atTop,s n∈K) :
    ∃ b∈K,Tendsto s (bracketZoomFilter : Filter ℕ) (𝓝 b) := by
  apply compact.ultrafilter_le_nhds' (bracketZoomFilter.map s)
  exact (Ultrafilter.of_le atTop) bounded

/-- On exhausting source balls, a scalar analytic observation of locally realized
bounded states has one entire analytic limit. Each local germ comes from the same
finite field, but representatives and signs may vary with the point and sequence.
The limiting function uses one filter at every center and for every observation. -/
theorem entire_ruler_observation (d : V) (K : Set RulerData) (compact : IsCompact K)
    (A : RulerData→ℝ) (an : AnalyticOnNhd ℝ A univ) (T : ℕ→V→ℝ)
    (exh : ∀ x R,∀ᶠ n in atTop,AnalyticOnNhd ℝ (fun v=>T n (x+v)) (ball (0:V) R))
    (actual : ∀ x : V,∀ᶠ n in atTop,∃ S : V→RulerData,S 0∈K ∧
      (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate d) S y) ∧
      (fun v=>T n (x+v)) =ᶠ[𝓝 (0:V)] A ∘ S) :
    let F:=fun x=>limUnder (bracketZoomFilter : Filter ℕ) (fun n=>T n x)
    AnalyticOnNhd ℝ F univ ∧ ∀ x,Tendsto (fun n=>T n x) (bracketZoomFilter : Filter ℕ) (𝓝 (F x)) := by
  classical
  intro F
  obtain ⟨r,pr,joint⟩:=uniform_joint_ruler_charts d compact
  have localAt (x : V) : ∃ f : V→ℝ,AnalyticAt ℝ f x ∧
      (∀ᶠ y in 𝓝 x,F y=f y) ∧ Tendsto (fun n=>T n x) (bracketZoomFilter : Filter ℕ) (𝓝 (F x)):=by
    let good (n : ℕ) (S : V→RulerData):=S 0∈K ∧ (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate d) S y) ∧
        (fun v=>T n (x+v)) =ᶠ[𝓝 (0:V)] A ∘ S
    let S (n : ℕ) : V→RulerData:=if h : ∃ s,good n s then h.choose else fun _=>0
    have ok : ∀ᶠ n in atTop,good n (S n):=(actual x).mono fun n hn=>by
      have hg : ∃ s,good n s:=hn
      dsimp only [S];rw [dif_pos hg];exact hg.choose_spec
    let b:=fun n=>S n 0
    obtain ⟨p,pk,lim⟩:=bracket_zoom_cluster K compact b (ok.mono fun _ h=>h.1)
    obtain ⟨H,fam⟩:=joint p pk
    have slice (v : V) {a : RulerData} (h : AnalyticAt ℝ H (v,a)) :
        AnalyticAt ℝ (fun z=>A (H (z,a))) v:=(an _ trivial).comp (h.comp (f:=fun z : V=>(z,a)) (analyticAt_id.prod analyticAt_const))
    have eq : ∀ᶠ n in (bracketZoomFilter : Filter ℕ),EqOn (fun v=>T n (x+v)) (fun v=>A (H (v,b n))) (ball 0 r):=by
      filter_upwards [lim.eventually fam,(Ultrafilter.of_le atTop) ok,(Ultrafilter.of_le atTop) (exh x r)] with n h rep reg
      have germ:=h.2 (S n) rfl rep.2.1
      exact reg.eqOn_of_preconnected_of_eventuallyEq (fun v hv=>slice v (h.1 v hv))
        (convex_ball (0:V) r).isPreconnected (mem_ball_self pr) (rep.2.2.trans (germ.fun_comp A).symm)
    have conv (v : V) (hv : v∈ball (0:V) r) : Tendsto (fun n=>T n (x+v)) (bracketZoomFilter : Filter ℕ) (𝓝 (A (H (v,p)))):=by
      have c:=(an (H (v,p)) trivial).continuousAt.tendsto.comp
        ((fam.self_of_nhds.1 v hv).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds lim))
      exact c.congr' (eq.mono fun n hn=>(hn hv).symm)
    let f:=fun y : V=>A (H (y-x,p))
    have aff : AnalyticAt ℝ (fun y : V=>y-x) x:=analyticAt_id.sub analyticAt_const
    have af : AnalyticAt ℝ f x:=(slice _ (fam.self_of_nhds.1 _ (by simp [pr]))).comp aff
    have nb : ∀ᶠ y in 𝓝 x,y-x∈ball (0:V) r:=aff.continuousAt.eventually (by change ball (0:V) r∈𝓝 (x-x);rw [sub_self];exact ball_mem_nhds _ pr)
    have matchF : ∀ᶠ y in 𝓝 x,F y=f y:=nb.mono fun y hy=>by simpa [F,f] using (conv (y-x) hy).limUnder_eq
    have cx:=conv 0 (mem_ball_self pr)
    refine ⟨f,af,matchF,?_⟩
    simpa [F,show F x=A (H (0,p)) by simpa [F] using cx.limUnder_eq] using cx
  exact ⟨fun x _=>by obtain ⟨f,an,eq,_⟩:=localAt x;exact an.congr (Filter.EventuallyEq.symm eq),fun x=>(localAt x).choose_spec.2.2⟩

end
end Ericksen.Plane.Dilation
