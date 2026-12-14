import Ericksen.BoundedRulerData

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local

/-- The entire Cartesian system has an analytic solution at a limit of initial
values of genuine solution germs. Each input germ may have its own domain. -/
theorem analytic_ruler_germ_of_limit (d : V) (S : ℕ → V → RulerData) {b : RulerData}
    (lim : Tendsto (fun n => S n 0) atTop (𝓝 b))
    (law : ∀ n, ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (S n) x) :
    ∃ r>0, ∃ T : V → RulerData, T 0=b ∧ AnalyticOnNhd ℝ T (ball 0 r) ∧
      (∀ x∈ball 0 r, spatialLaw (cartesianRate d) T x) ∧
      (∀ w, Tendsto (fun n => cartesianWord w (S n) 0) atTop (𝓝 (cartesianWord w T 0))) ∧
      ∀ (p : RulerData → ℝ) (k : ℝ), AnalyticOnNhd ℝ p univ →
        (∀ n, ∀ᶠ x in 𝓝 (0:V), p (S n x)=k) → ∀ x∈ball 0 r, p (T x)=k := by
  obtain ⟨H,r,pr,near⟩ := analytic_endpoint_patch (cartesianRate d) (cartesianArcLift d) b
  let F (a : RulerData) (x : V) := H (x,a)
  have zero : (0:V)∈ball 0 r := mem_ball_self pr
  have slice {a : RulerData} {x : V} (h : AnalyticAt ℝ H (x,a)) : AnalyticAt ℝ (F a) x :=
    h.comp (f := fun y : V => (y,a)) (analyticAt_id.prod analyticAt_const)
  have base := near.self_of_nhds.1
  have data : ∀ᶠ n in atTop, F (S n 0) 0=S n 0 ∧
      ∀ x∈ball 0 r, spatialLaw (cartesianRate d) (F (S n 0)) x := by
    filter_upwards [lim.eventually near] with n h
    have eq : F (S n 0) =ᶠ[𝓝 (0:V)] S n := h.2 (S n) rfl (law n)
    refine ⟨eq.self_of_nhds,analytic_spatialLaw (fun x hx => slice (h.1 x hx))
      (convex_ball _ _).isPreconnected zero ?_⟩
    filter_upwards [eq.eventuallyEq_nhds,law n] with x ex lx
    exact ⟨lx.1.congr_of_eventuallyEq ex,fun i => by rw [ex.fderiv_eq,ex.self_of_nhds]; exact lx.2 i⟩
  have value (x : V) (hx : x∈ball 0 r) :
      Tendsto (fun n => F (S n 0) x) atTop (𝓝 (F b x)) :=
    (base x hx).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds lim)
  have at0 : F b 0=b := tendsto_nhds_unique (value 0 zero) (lim.congr' (data.mono fun _ h => h.1.symm))
  have derivative (x : V) (a : RulerData) (h : AnalyticAt ℝ H (x,a)) (i : Fin 3) :
      fderiv ℝ (F a) x (basisVector i) = fderiv ℝ H (x,a) (basisVector i,0) := by
    have m := h.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜:=ℝ) a x))
    exact DFunLike.congr_fun m.fderiv (basisVector i)
  have full (x : V) (hx : x∈ball 0 r) : spatialLaw (cartesianRate d) (F b) x := by
    refine ⟨(slice (base x hx)).differentiableAt,?_⟩
    intro i
    let dir : V × RulerData := (basisVector i,0)
    have left := (((ContinuousLinearMap.apply ℝ RulerData dir).analyticAt _).comp
      (base x hx).fderiv).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds lim : Tendsto (fun n => (x,S n 0)) atTop (𝓝 (x,b)))
    have right := (cartesianRate_analytic d i (F b x) trivial).continuousAt.tendsto.comp (value x hx)
    rw [derivative x b (base x hx) i]
    apply tendsto_nhds_unique left (right.congr' ?_)
    filter_upwards [data,lim.eventually near] with n dn hn
    exact ((dn.2 x hx).2 i).symm.trans (derivative x (S n 0) (hn.1 x hx) i)
  refine ⟨r,pr,F b,at0,fun x hx => slice (base x hx),full,?_,?_⟩
  · intro w
    have germ : ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (F b) x :=
      mem_of_superset (ball_mem_nhds 0 pr) full
    rw [(cartesianWord_germ germ w).self_of_nhds,Function.comp_apply,at0]
    exact ((rulerWord_analytic d w b trivial).continuousAt.tendsto.comp lim).congr
      (fun n => (cartesianWord_germ (law n) w).self_of_nhds.symm)
  · intro p k reg germ x hx
    apply tendsto_nhds_unique ((reg _ trivial).continuousAt.tendsto.comp (value x hx))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [lim.eventually near] with n h
    have eq : F (S n 0) =ᶠ[𝓝 (0:V)] S n := h.2 (S n) rfl (law n)
    have an : AnalyticOnNhd ℝ (p ∘ F (S n 0)) (ball 0 r) :=
      reg.comp (fun z hz => slice (h.1 z hz)) (mapsTo_univ _ _)
    apply Eq.symm
    apply an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=k))
      (convex_ball _ _).isPreconnected zero _ hx
    filter_upwards [eq,germ n] with y he hp
    exact (congrArg p he).trans hp

end
end Ericksen.Frame
