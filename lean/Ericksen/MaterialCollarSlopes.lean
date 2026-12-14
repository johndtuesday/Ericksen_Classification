import Ericksen.MaterialRealizedCollar

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The ordered forward and inverse force readings of a marked chart. -/
def materialSlopePair {d} (f : BasedFrame d) (Y D : Generator 1) : ℝ × ℝ :=
  (dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords),
    dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point))

/-- Every sufficiently close marked frame continuing the same forward germ
retains both slopes. Equality of the inverse germs uses local chart inverses
at the common image and needs no global injectivity of the placement. -/
theorem material_slope_neighborhood {d} (f : BasedFrame d) (Y D : Generator 1)
    (push : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (Y.field z)=D.field (placed f.chart z)) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ h : BasedFrame d,h.chart.base.coords=x →
      placed h.chart =ᶠ[𝓝 x] placed f.chart → materialSlopePair h Y D=materialSlopePair f Y D := by
  let pair:=materialSlopePair f Y D
  obtain ⟨src,tgt⟩:=proper_marked_pressure_data f Y D pair.1 pair.2 push rfl rfl
  have ct : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point):=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  filter_upwards [src,ct.eventually tgt,f.chart.openSource.mem_nhds f.chart.hasBase] with x sx tx hx
  intro h base germ
  have atH : x∈h.chart.source:=base ▸ h.chart.hasBase
  have same:=inverse_germ_from_forward_overlap f.chart h.chart hx atH germ.symm
  have im : h.point=placed f.chart x:=by change placed h.chart h.chart.base.coords=_;rw [base,germ.self_of_nhds]
  have a:=((proper_data_congr germ Y D pair.1 _).mpr sx).2.1
  have b:=((proper_data_congr same D Y pair.2 _).mp tx).2.1
  apply Prod.ext
  · change dot (divergence (pullMetric (placed h.chart)) h.chart.base.coords) (Y.field h.chart.base.coords)=pair.1
    rwa [base]
  · change dot (divergence (pullMetric (inverseCoord h.chart)) h.point) (D.field h.point)=pair.2
    rwa [im]

/-- Both slopes at the original mark persist across a connected material ball
for every physical representative of its forward germ, including points on
different local inverse sheets over a common spatial coordinate. -/
theorem material_ball_slopes {d r} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (P : MaterialPlacementBall f r) (pr : 0<r) (Y D : Generator 1)
    (push : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (Y.field z)=D.field (placed f.chart z))
    {y} (hy : y∈ball f.chart.base.coords r) (h : BasedFrame d) (mark : h.chart.base.coords=y)
    (germ : placed h.chart =ᶠ[𝓝 y] P.forward) : materialSlopePair h Y D=materialSlopePair f Y D := by
  classical
  let B:=ball f.chart.base.coords r
  choose k based image fw using fun z : B=>material_ball_frame_at pos inj P pr z.property
  let reading:=fun z : B=>materialSlopePair (k z) Y D
  have move:=material_ball_match P pr Y D push
  have near (z : B) : ∀ᶠ a in 𝓝 z.val,∀ h : BasedFrame d,h.chart.base.coords=a →
      placed h.chart =ᶠ[𝓝 a] P.forward → materialSlopePair h Y D=reading z := by
    have localPush : ∀ᶠ x in 𝓝 (k z).chart.base.coords,fderiv ℝ (placed (k z).chart) x (Y.field x)=D.field (placed (k z).chart x):=by
      rw [fw,based];exact Filter.mem_of_superset (isOpen_ball.mem_nhds z.property) move
    have eq:=material_slope_neighborhood (k z) Y D localPush
    rwa [based,fw] at eq
  have lc : IsLocallyConstant reading:=(IsLocallyConstant.iff_eventually_eq _).mpr (fun z=>
    (continuous_subtype_val.continuousAt.tendsto.eventually (near z)).mono (fun t ht=>ht (k t) (based t) ((fw t) ▸ Filter.EventuallyEq.rfl)))
  letI : PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_ball f.chart.base.coords r).isPreconnected
  let o : B:=⟨f.chart.base.coords,mem_ball_self pr⟩
  let z : B:=⟨y,hy⟩
  have start:=(near o).self_of_nhds f rfl P.agrees.symm
  have finish:=(near z).self_of_nhds h mark germ
  exact finish.trans ((lc.apply_eq_of_isPreconnected isPreconnected_univ (x:=z) (y:=o) trivial trivial).trans start.symm)

/-- A fixed band gives a single collar width before all coherent center
families. At every new point an actual original-spectrum frame realizes
the glued germ, both matched generators and both original force readings. -/
theorem material_realized_collar_with_slopes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ r>0,∀ (C U : Set V) (f : C → BasedFrame d) (old : V → V),
    (∀ a,(f a).chart.base.coords=a.val ∧ materialCircleMember c (f a) ∧ placed (f a).chart =ᶠ[𝓝 a.val] old) →
    IsOpen U → ∀ π : V → V,ContinuousOn π U → MapsTo π U C → (∀ y∈U,y∈ball (π y) r) →
    ∃ F : V → V,AnalyticOnNhd ℝ F U ∧ (∀ y∈U,π y=y → F =ᶠ[𝓝 y] old) ∧
      ∀ y∈U,(jac F y).det=1 ∧ ∃ h : BasedFrame d,h.chart.base.coords=y ∧ h.point=F y ∧
        placed h.chart =ᶠ[𝓝 y] F ∧ materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
        ∀ᶠ x in 𝓝 y,fderiv ℝ (placed h.chart) x (c.material.field x)=c.spatial.field (placed h.chart x) := by
  obtain ⟨r,pr,ext⟩:=material_circle_collar pos inj c
  refine ⟨r,pr,?_⟩;intro C U f old seed op π ct maps tube
  obtain ⟨F,an,roots,localP⟩:=ext C U f old seed op π ct maps tube
  refine ⟨F,an,roots,?_⟩;intro y hy
  obtain ⟨vol,_,g,P,member,mem,germ⟩:=localP y hy
  obtain ⟨h,mark,image,fw⟩:=material_ball_frame_at pos inj P pr mem
  obtain ⟨_,_,_,mk,_,_⟩:=member
  have law:=material_ball_match P pr _ _ mk.matched
  have slopes:=material_ball_slopes pos inj P pr _ _ mk.matched mem h mark (fw ▸ Filter.EventuallyEq.rfl)
  exact ⟨vol,h,mark,image.trans germ.self_of_nhds.symm,fw ▸ germ.symm,slopes.trans (Prod.ext mk.forward mk.inverse),
    fw ▸ Filter.mem_of_superset (isOpen_ball.mem_nhds mem) law⟩

end
end Ericksen.Plane.Dilation
