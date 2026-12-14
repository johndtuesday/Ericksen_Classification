import Ericksen.OppositePolarBand
import Ericksen.InversePatchEquilibrium

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- A matched analytic forward representative on a connected material
neighborhood satisfies the physical generator equation everywhere there. -/
theorem polar_ball_match {d} (f : BasedFrame d) (Y D : Generator 1) {U : Set V} (conn : IsPreconnected U)
    (mem : f.chart.base.coords∈U) (F : V → V) (analytic : AnalyticOnNhd ℝ F U)
    (agree : F =ᶠ[𝓝 f.chart.base.coords] placed f.chart)
    (match_ : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    ∀ x∈U,fderiv ℝ F x (Y.field x)=D.field (F x) := by
  have fa (G : Generator 1) (x : V) : AnalyticAt ℝ G.field x:=by
    change AnalyticAt ℝ (fun y : V=>(1:ℝ) • y+G.rotation y+G.translation) x
    simp only [one_smul]
    exact (analyticAt_id.add (G.rotation.analyticAt x)).add analyticAt_const
  have left : AnalyticOnNhd ℝ (fun x=>fderiv ℝ F x (Y.field x)) (U):=by
    intro x hx;exact (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V).analyticAt_bilinear _ |>.comp ((fa Y x).prod (analytic x hx).fderiv)
  have right : AnalyticOnNhd ℝ (fun x=>D.field (F x)) (U):=fun x hx=>(fa D _).comp (analytic x hx)
  apply left.eqOn_of_preconnected_of_eventuallyEq right conn mem
  filter_upwards [agree,agree.fderiv (𝕜:=ℝ),match_] with x h j eq
  rw [h,j];exact eq


/-- Actual physical representatives of one matched placement on a connected
open set share both force readings, including after taking reciprocal charts. -/
theorem polar_ball_slopes {d} (f : BasedFrame d) (Y D : Generator 1) {U : Set V}
    (op : IsOpen U) (conn : IsPreconnected U) (mem : f.chart.base.coords∈U)
    (F : V → V) (agree : F =ᶠ[𝓝 f.chart.base.coords] placed f.chart)
    (move : ∀ x∈U,fderiv ℝ F x (Y.field x)=D.field (F x))
    (actual : ∀ x∈U,∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart=F)
    {y} (hy : y∈U) (h : BasedFrame d) (mark : h.chart.base.coords=y)
    (germ : placed h.chart =ᶠ[𝓝 y] F) : materialSlopePair h Y D=materialSlopePair f Y D := by
  classical
  let B:=U
  choose k based fw using fun z : B=>actual z.val z.property
  let reading:=fun z : B=>materialSlopePair (k z) Y D
  have near (z : B) : ∀ᶠ a in 𝓝 z.val,∀ h : BasedFrame d,h.chart.base.coords=a →
      placed h.chart =ᶠ[𝓝 a] F → materialSlopePair h Y D=reading z := by
    have localPush : ∀ᶠ x in 𝓝 (k z).chart.base.coords,fderiv ℝ (placed (k z).chart) x (Y.field x)=D.field (placed (k z).chart x):=by
      rw [fw,based];exact Filter.mem_of_superset (op.mem_nhds z.property) move
    have eq:=material_slope_neighborhood (k z) Y D localPush
    rwa [based,fw] at eq
  have lc : IsLocallyConstant reading:=(IsLocallyConstant.iff_eventually_eq _).mpr (fun z=>
    (continuous_subtype_val.continuousAt.tendsto.eventually (near z)).mono (fun t ht=>ht (k t) (based t) ((fw t) ▸ Filter.EventuallyEq.rfl)))
  letI : PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp conn
  let o : B:=⟨f.chart.base.coords,mem⟩
  let z : B:=⟨y,hy⟩
  have start:=(near o).self_of_nhds f rfl agree.symm
  have finish:=(near z).self_of_nhds h mark germ
  exact finish.trans ((lc.apply_eq_of_isPreconnected isPreconnected_univ (x:=z) (y:=o) trivial trivial).trans start.symm)

/-- The reciprocal physical frame has the inverse spectrum, exchanged force
readings, and the original forward placement as its inverse. -/
theorem reciprocal_physical_seed {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d)
    (Y D : Generator 1)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    ∃ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart ∧ g.chart.base.coords=f.point ∧
      g.point=f.chart.base.coords ∧ inverseCoord g.chart=placed f.chart ∧
      materialSlopePair g D Y=(materialSlopePair f Y D).swap ∧
      ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y (D.field y)=Y.field (placed g.chart y) := by
  obtain ⟨g,ch⟩:=basedFrame_of_chart _ (reciprocal_equilibrium f pos) _ (fun _ _ e=>inj (inv_injective e)) (reciprocal_spectral_germ f pos)
  have mark : g.point=f.chart.base.coords:=by change placed g.chart g.chart.base.coords=_;rw [ch];exact (reciprocal_mark_volume _ f.inc.1).1
  refine ⟨g,ch,by rw [ch];rfl,mark,by rw [ch];rfl,?_,by rw [ch];exact inverse_proper_match _ _ _ law⟩
  unfold materialSlopePair;rw [mark,ch];rfl

/-- A bounded reciprocal bracket gives a forward ball in the original
material ruler. Every point has an original-spectrum chart with the same
placement, both force slopes and the prescribed generator equation. -/
theorem reciprocal_bracket_forward_balls {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand)
    {M : ℝ} (hm : 0≤M) :
    ∃ w>0,∀ (f : BasedFrame d) (g : BasedFrame (fun i=>(d i)⁻¹)),g.chart=reciprocalChart f.chart →
      ‖brackets g.state‖≤M → materialSlopePair f c.material c.spatial=(c.forwardSlope,c.inverseSlope) →
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (c.material.field y)=c.spatial.field (placed f.chart y)) →
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.chart.base.coords w) ∧ F =ᶠ[𝓝 f.chart.base.coords] placed f.chart ∧
        ∀ x∈ball f.chart.base.coords w,∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart=F ∧
          materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
          ∀ᶠ y in 𝓝 x,fderiv ℝ F y (c.material.field y)=c.spatial.field (F y) := by
  let d' : V:=fun i=>(d i)⁻¹
  have pp : ∀ i,0<d' i:=fun i=>inv_pos.mpr (pos i)
  have jj : Function.Injective d':=fun _ _ e=>inj (inv_injective e)
  obtain ⟨w,pw,balls⟩:=uniform_inverse_frame_patch d' (isolated_both_rulers pp jj).1 pp jj M hm
  refine ⟨w,pw,?_⟩;intro f g ch bound sl law
  obtain ⟨P⟩:=balls g bound
  have mark : g.point=f.chart.base.coords:=by change placed g.chart g.chart.base.coords=_;rw [ch];exact (reciprocal_mark_volume _ f.inc.1).1
  have an:=P.analytic;rw [mark] at an
  have germ:=P.agrees;rw [mark,ch] at germ
  have actual (x) (hx : x∈ball f.chart.base.coords w) : ∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart=P.inverse := by
    obtain ⟨k,m,_,_,inv,_,_⟩:=P.frame_at pw (mark.symm ▸ hx)
    obtain ⟨h,eq⟩:=basedFrame_of_chart _ (reciprocal_equilibrium k pp) d inj (by simpa [d'] using reciprocal_spectral_germ k pp)
    exact ⟨h,by rw [eq];exact m,by rw [eq];exact inv⟩
  have mv:=polar_ball_match f _ _ (convex_ball _ _).isPreconnected (mem_ball_self pw) P.inverse an germ law
  refine ⟨P.inverse,an,germ,?_⟩;intro x hx
  obtain ⟨h,b,fw⟩:=actual x hx
  exact ⟨h,b,fw,(polar_ball_slopes f _ _ isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self pw) P.inverse germ mv
    actual hx h b (fw ▸ EventuallyEq.rfl)).trans sl,Filter.mem_of_superset (isOpen_ball.mem_nhds hx) mv⟩

end
end Ericksen.Plane.Dilation
