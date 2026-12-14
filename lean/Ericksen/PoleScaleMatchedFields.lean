import Ericksen.PoleDistanceBracketFloor

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Joint analyticity of the inverse ruler derivative applied to a variable
velocity, used both before and after taking the limit. -/
theorem pole_inverse_velocity_analytic (d : V) (z : RulerData×V) :
    AnalyticAt ℝ (fun p : RulerData×V=>inverseDifferential d p.1 p.2) z := by
  have ex (p : RulerData×V) : inverseDifferential d p.1 p.2=∑ i,p.2 i • inverseDifferential d p.1 (basisVector i):=by
    conv_lhs => rw [←basis_sum p.2,map_sum]
    simp only [map_smul]
  simp_rw [ex]
  exact Finset.univ.analyticAt_sum fun i _=>(((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp analyticAt_snd).smul
    ((inverseDifferential_analytic d _ _ trivial).comp analyticAt_fst)

/-- At arbitrary positive physical zoom length the inverse matching equation
contains the two actual base velocities and increments linear in that length. -/
theorem pole_scale_match_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : BasedFrame d)
    (δ : ℝ) (pd : 0<δ) (s t : Generator 1)
    (push : ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y (s.field y)=t.field (placed g.chart y)) :
    let X:=radiusRulers g δ
    ∀ᶠ x in 𝓝 (0:V),inverseDifferential d (X x) (t.field g.point+δ • properIncrement t x)=
      s.field (inverseCoord g.chart g.point)+δ • properIncrement s (inverseProjection (X x)) := by
  intro X
  let ψ:=inverseCoord g.chart
  let a:=g.point
  have cv : Tendsto (undilate a δ) (𝓝 0) (𝓝 a):=by
    have con : Continuous (undilate a δ):=continuous_const.add (continuous_const.smul continuous_id)
    simpa [undilate] using (con.continuousAt (x:=0)).tendsto
  have dom:=g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase)
  filter_upwards [(radius_ruler_mark g pd pos inj).2.2,cv.eventually dom,cv.eventually (inverse_proper_match g.chart s t push)] with x law hx matchF
  have dif:=(g.chart.smoothInverse.contDiffAt (g.chart.openTarget.mem_nhds hx)).differentiableAt (by simp)
  have vmap : inverseDifferential d (X x)=fderiv ℝ ψ (undilate a δ x):=by
    calc
      _ = fderiv ℝ (inverseProjection ∘ X) x:=(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw law)).fderiv.symm
      _ = _:=zoomMap_derivative a (ψ a) pd.ne' dif
  have pt : ψ (undilate a δ x)=ψ a+δ • inverseProjection (X x):=by
    change _=ψ a+δ • δ⁻¹ • (ψ (undilate a δ x)-ψ a)
    rw [smul_smul,mul_inv_cancel₀ pd.ne',one_smul];abel
  rw [vmap,←proper_zoom_velocity]
  exact matchF.trans (by change s.field (ψ (undilate a δ x))=_;rw [pt,proper_zoom_velocity])

/-- For any pole-distance sequence whose marked similarities have limiting
velocities, the inverse map of the smooth local ruler limit intertwines those
translations throughout its common Cartesian ball. -/
theorem pole_distance_matched_translations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ→BasedFrame d) (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) (small : Tendsto δ atTop (𝓝 0))
    (s t : Generator 1) (u v : V)
    (cu : Tendsto (fun n=>s.field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u))
    (cv : Tendsto (fun n=>t.field (g n).point) atTop (𝓝 v))
    (push : ∀ n,∀ᶠ y in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) y (s.field y)=t.field (placed (g n).chart y))
    {r : ℝ} (pr : 0<r) (T : V→RulerData) (jet : RulerJetLimit d r (fun n=>radiusRulers (g n) (δ n)) T) :
    ∀ x∈ball (0:V) r,fderiv ℝ (inverseProjection ∘ T) x v=u := by
  obtain ⟨A,rep,jets⟩:=jet.representatives
  let vel (n : ℕ) (x : V):=t.field (g n).point+δ n • properIncrement t x
  have all (n) : EqOn (fun x=>inverseDifferential d (A n x) (vel n x))
      (fun x=>s.field (inverseCoord (g n).chart (g n).point)+δ n • properIncrement s (inverseProjection (A n x))) (ball (0:V) r):=by
    have av (x) : AnalyticAt ℝ (vel n) x:=analyticAt_const.add ((analyticAt_const (v:=δ n)).smul ((properIncrement t).analyticAt x))
    have al : AnalyticOnNhd ℝ (fun x=>inverseDifferential d (A n x) (vel n x)) (ball (0:V) r):=fun x hx=>
      (pole_inverse_velocity_analytic d _).comp (f:=fun y=>(A n y,vel n y)) (((rep n).1 x hx).prod (av x))
    apply al.eqOn_of_preconnected_of_eventuallyEq (fun x hx=>analyticAt_const.add ((analyticAt_const (v:=δ n)).smul
      (((properIncrement s).analyticAt _).comp ((inverseProjection.analyticAt _).comp ((rep n).1 x hx))))) (convex_ball _ _).isPreconnected (mem_ball_self pr)
    filter_upwards [(rep n).2.1,pole_scale_match_germ pos inj (g n) _ (pd n) s t (push n)] with x hx eq
    change inverseDifferential d (A n x) (vel n x)=s.field (inverseCoord (g n).chart (g n).point)+δ n • properIncrement s (inverseProjection (A n x))
    rw [hx];exact eq
  intro x hx
  have ax : Tendsto (fun n=>A n x) atTop (𝓝 (T x)):=(jets []).tendsto_at hx
  have vx : Tendsto (fun n=>vel n x) atTop (𝓝 v):=by simpa [vel] using cv.add (small.smul (tendsto_const_nhds (x:=properIncrement t x)))
  have lh:=(pole_inverse_velocity_analytic d _).continuousAt.tendsto.comp (ax.prodMk_nhds vx)
  have rh:=cu.add (small.smul (((properIncrement s).continuous.comp inverseProjection.continuous).continuousAt.tendsto.comp ax))
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw (jet.law x hx))).fderiv]
  exact tendsto_nhds_unique lh ((by simpa using rh : Tendsto _ atTop (𝓝 u)).congr (fun n=>(all n hx).symm))

end
end Ericksen.Plane.Dilation
