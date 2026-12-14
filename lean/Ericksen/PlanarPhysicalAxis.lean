import Ericksen.PlanarClockAcceleration
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Integrating the normal-clock ODE on a common interval gives a
single unit direction for all nearby planar leaves. The initial normal
velocity may vanish. -/
theorem planar_clock_fixed_axis {N : V→V} (sn : ContDiffAt ℝ 3 N 0)
    (flat : ∀ᶠ y in 𝓝 (0:V),∀ i : Fin 3,i≠0 → pd i N y=0)
    (accel : ∀ᶠ y in 𝓝 (0:V),pd 0 (pd 0 N) y=dot (pd 0 (pd 0 N) y) (N y) • N y) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 (0:V),dot d (N y)=0 := by
  let S (t : ℝ) : V:=t • basisVector 0
  let n:=N ∘ S;let v:=pd 0 N ∘ S;let acc:=pd 0 (pd 0 N) ∘ S
  let q:=fun t=>dot (acc t) (n t)
  have ds (t : ℝ) : HasDerivAt S (basisVector 0) t:=by simpa [S] using (hasDerivAt_id t).smul_const (basisVector 0)
  have lim : Tendsto S (𝓝 0) (𝓝 0):=by simpa [S] using (ds 0).continuousAt.tendsto
  have jets : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousAt q t ∧ HasDerivAt n (v t) t ∧ HasDerivAt v (q t • n t) t:=by
    filter_upwards [lim.eventually (sn.eventually (by decide)),lim.eventually accel] with t s h
    have sv:=normal_pd_regular (k:=2) s 0
    have ca:=(normal_pd_regular (k:=1) sv 0).continuousAt.comp (ds t).continuousAt
    have cn:=s.continuousAt.comp (ds t).continuousAt
    have pairs (i : Fin 3):=(continuousAt_pi.mp ca i).mul (continuousAt_pi.mp cn i)
    refine ⟨by simpa only [q,acc,n,Function.comp_def,dot,Fin.sum_univ_three] using ((pairs 0).add (pairs 1)).add (pairs 2), (s.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (ds t),?_⟩
    exact h ▸ (sv.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (ds t)
  obtain ⟨r,pr,inc⟩:=Metric.mem_nhds_iff.mp jets
  obtain ⟨d,unit,all⟩:=planar_leaf_fixed_direction (P:=fun _=>0) (q:=q) (convex_ball (0:ℝ) r).ordConnected (Metric.mem_ball_self pr)
    continuousOn_const (fun t ht=>(inc ht).1.continuousWithinAt) (fun t ht=>⟨(inc ht).2.1,by simpa using (inc ht).2.2⟩)
  refine ⟨d,unit,?_⟩
  have coord : Tendsto (fun y : V=>y 0) (𝓝 0) (𝓝 0):=(continuous_apply (0:Fin 3)).tendsto (0:V)
  filter_upwards [planar_freeze_leaf (sn.of_le (by decide)) flat,coord.eventually (Metric.ball_mem_nhds (0:ℝ) pr)] with y f mem
  rw [f];exact all _ mem

/-- The physical rank-zero branch in either Euclidean development, starting
from the measured normal spacing chart and the projector-derivative test. -/
theorem planar_axis_of_spacing {A : V→Mat} {m s : ℝ} {x : V} (ds : m≠s)
    (data : doubleSpacingGerm A m s x) (flat : ∀ᶠ y in 𝓝 x,¬nonplanarProjector A m s y) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 x,(A q).mulVec d=m • d := by
  obtain ⟨n,p,u,L,X,sn,_,line,_,base,src,_,sx,_,sl,ch,law⟩:=data
  subst x
  have unit:=ruling_chart_returns (P:=fun q=>dot (n q) (n q)=1) src (ch.mono fun _ h=>h.2.1)
  have rates:=planar_clock_rates ds sx sn sl ch line flat (law.mono fun _ h=>h.2.2.2) unit
  have reg:=sn.comp 0 sx
  have acc:=planar_clock_acceleration (sx.of_le (by decide)) (reg.of_le (by decide)) (sl.of_le (by decide)) ch (law.mono fun _ h=>h.1) rates
  obtain ⟨d,un,h⟩:=planar_clock_fixed_axis reg (rates.mono fun _ a=>a.1) acc
  refine ⟨d,un,?_⟩
  filter_upwards [ruling_chart_returns (P:=fun q=>dot d (n q)=0) src h,line] with y z dy
  apply (projector_kernel_iff m s ds _ _).mp
  rw [dy,line_dyad_action,show dot (n y) d=0 from (dotProduct_comm ..).trans z,zero_smul]

/-- The archived purely planar obligation from one physical positive
double spectrum and universal incompressible equilibrium. -/
theorem physical_planar_repeated_axis (c : Chart) (m s : ℝ) (inc : incompressible c) (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    (flat : ∀ᶠ q in 𝓝 (placed c c.base.coords),¬nonplanarProjector (spatialB c) m s q) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 (placed c c.base.coords),(spatialB c q).mulVec d=m • d :=
  planar_axis_of_spacing ds (physical_current_double_spacing c inc pm ps ds spec) flat

/-- Proposition C.5 gives a fixed spatial repeated axis on one connected
inverse chart. The planar clock supplies its own seed. Extension to the
entire prescribed connected set uses analyticity for either seed. -/
theorem physical_double_axis_on_chart (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    {U : Set V} (sub : U⊆c.target) (connected : IsPreconnected U) (base : U∈𝓝 (placed c c.base.coords))
    (analytic : ∀ y∈U,AnalyticAt ℝ (placed c) (inverseCoord c y)) :
    ∃ d : V,dot d d=1 ∧ ∀ q∈U,(spatialB c q).mulVec d=m • d := by
  by_cases rank : ∃ᶠ q in 𝓝 (placed c c.base.coords),nonplanarProjector (spatialB c) m s q
  · exact current_axis_of_frequent_rank_one c inc pm ps ds spec sub connected base analytic rank
  · obtain ⟨d,unit,near⟩:=physical_planar_repeated_axis c m s inc pm ps ds spec (not_frequently.mp rank)
    exact ⟨d,unit,repeated_plane_continuation d m connected (mem_of_mem_nhds base) (spatial_strain_analytic c sub analytic) near⟩

/-- The germ form of C.5 needs only analyticity of the forward placement
at the original material mark, besides the physical hypotheses. -/
theorem physical_double_axis_at_base (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    (an : AnalyticAt ℝ (placed c) c.base.coords) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 (placed c c.base.coords),(spatialB c q).mulVec d=m • d := by
  let x:=placed c c.base.coords
  have hy:=c.mapsTo _ c.hasBase
  have ci:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).continuousAt
  have ret : inverseCoord c x=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 x) (𝓝 c.base.coords):=ret ▸ ci.tendsto
  obtain ⟨r,pr,dom⟩:=Metric.mem_nhds_iff.mp ((lim.eventually an.eventually_analyticAt).and (c.openTarget.mem_nhds hy))
  have U:=Metric.ball_mem_nhds x pr
  obtain ⟨d,unit,all⟩:=physical_double_axis_on_chart c inc pm ps ds spec (fun y h=>(dom h).2) (convex_ball x r).isPreconnected U (fun y h=>(dom h).1)
  exact ⟨d,unit,Filter.mem_of_superset U all⟩

end
end Ericksen.Repeated
