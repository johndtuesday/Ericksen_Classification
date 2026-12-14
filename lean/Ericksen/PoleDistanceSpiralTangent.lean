import Ericksen.ClassifiedPoleRuler

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Restriction to a further strictly increasing subsequence preserves the same
local analytic limit, its complete Cartesian jets and its finite representatives. -/
theorem pole_jet_subsequence {d r X T} (jet : RulerJetLimit d r X T) (φ : ℕ→ℕ) (mono : StrictMono φ) :
    RulerJetLimit d r (X ∘ φ) T := by
  obtain ⟨A,rep,con⟩:=jet.representatives
  exact ⟨jet.analytic,jet.law,A ∘ φ,fun n=>rep _,fun w=>(con w).seq_tendstoUniformlyOn φ mono.tendsto_atTop⟩

/-- At moving physical frames with a positive two-sided pole-distance bracket
bound and matched centered similarities, the actual ruler limit is a nonaffine
spiral. Given its local agreement with the lifted limit tensor, the spatial
spiral axis, translated from the marked origin, is exactly the omitted line. -/
theorem pole_distance_spiral_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ→BasedFrame d) (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) (small : Tendsto δ atTop (𝓝 0))
    (m M : ℝ) (pm : 0<m) (bd : ∀ n,δ n*‖brackets (g n).state‖∈Icc m M)
    (Y D : Generator 1) (q : V) (cen : D.field q=0) (K : Set V) (ck : IsCompact K) (away : (0:V)∉K)
    (band : ∀ n,(g n).point-q∈K)
    (push : ∀ n,∀ᶠ y in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) y (Y.field y)=D.field (placed (g n).chart y))
    {r : ℝ} (pr : 0<r) (T : V→RulerData) (jet : RulerJetLimit d r (fun n=>radiusRulers (g n) (δ n)) T)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (o : V)
    (ag : L =ᶠ[𝓝 o] fun y=>Frame.stateStrain d (T (tubeLogPosition y-tubeLogPosition o))) :
    ∃ (u v : V) (a : TranslationChartAt d T (ball (0:V) r) u v 0) (C : AlignedCylinder a.frame.chart u v),
      u≠0 ∧ v≠0 ∧ Set.range (fun h=>C.h.act (cyl 0 0 h)+tubeLogPosition o)={y : V | y 0=0 ∧ y 1=0} := by
  let X:=fun n=>radiusRulers (g n) (δ n)
  have cap : 0≤M:=pm.le.trans ((bd 0).1.trans (bd 0).2)
  have mem : T 0∈boundedBasedData d M:=(compact_boundedBasedData d (isolated_both_rulers pos inj).1 cap).isClosed.mem_of_tendsto
    (jet.at_mark pr) (Eventually.of_forall fun n=>(rescaled_frame_observation pos inj (g n) _ _ (pd n) (bd n).2).1)
  have ct : Continuous (fun x : RulerData=>‖brackets x.1‖):=by unfold brackets;fun_prop
  have low : m≤‖brackets (T 0).1‖:=by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (ct.continuousAt.tendsto.comp (jet.at_mark pr))
    intro n;change m≤‖brackets (radiusRulers _ _ 0).1‖
    rw [(radius_ruler_mark _ (pd n) pos inj).1,(block_dilation ..).1,norm_smul,Real.norm_of_nonneg (pd n).le]
    exact (bd n).1
  obtain ⟨φ,mono,u,v,nu,nv,cu,cv⟩:=polar_target_velocity_limits pos g Y D q cen K ck away band (fun n=>(push n).self_of_nhds)
  have mark (a : BasedFrame d) : inverseCoord a.chart a.point=a.chart.base.coords:=congrArg Material.coords (a.chart.leftInv _ a.chart.hasBase)
  have tr:=pole_distance_matched_translations pos inj (g ∘ φ) (δ ∘ φ) (fun n=>pd _) (small.comp mono.tendsto_atTop)
    Y D u v (by simpa only [mark,Function.comp_apply] using cu) cv (fun n=>push _) pr T (pole_jet_subsequence jet φ mono)
  obtain ⟨a,⟨C⟩⟩:=classified_pole_ruler pos inj g δ pd pr T jet mem (norm_pos_iff.mp (pm.trans_le low)) u v nu tr
  refine ⟨u,v,a,C,nu,nv,recentered_spatial_centerline C L an o a.marked ?_⟩
  have at0 : (0:V)∈a.frame.chart.target:=Eq.mp (congrArg (fun p : V=>p∈a.frame.chart.target) a.marked) (a.frame.chart.mapsTo _ a.frame.chart.hasBase)
  have dest : Tendsto (fun y=>tubeLogPosition y-tubeLogPosition o) (𝓝 o) (𝓝 0):=by
    simpa using ((pole_log_position_analytic o).sub (analyticAt_const (v:=tubeLogPosition o))).continuousAt.tendsto
  filter_upwards [ag,dest.eventually (a.frame.chart.openTarget.mem_nhds at0)] with y hy h
  exact hy.trans (a.strain _ h).symm

end
end Ericksen.Plane.Dilation
