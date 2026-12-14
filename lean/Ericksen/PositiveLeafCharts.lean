import Ericksen.LeafExteriorCalculus
import Ericksen.ReciprocalChart

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A smooth, positively oriented coordinate reading at the mark is the
placement of a genuine chart on a possibly smaller open neighborhood. -/
theorem chart_of_positive_reading {f : V → V} {z : V}
    (smooth : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y) (pos : 0<(jac f z).det) :
    ∃ c : Chart,c.base.coords=z ∧ placed c=f := by
  have s:=smooth.self_of_nhds
  have ct : ContinuousAt (jac f) z := by
    apply continuousAt_pi.mpr;intro i;apply continuousAt_pi.mpr;intro j
    exact (continuous_apply i).continuousAt.comp (g:=fun v : V=>v i)
      (((s.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt)
  have near := (continuous_id.matrix_det.continuousAt.comp ct).eventually (Ioi_mem_nhds pos)
  obtain ⟨U,hU,op,member⟩:=mem_nhds_iff.mp (smooth.and near)
  have equiv (y) (h : y∈U) : ∃ L : V ≃L[ℝ] V,(L : V →L[ℝ] V)=fderiv ℝ f y := by
    have p : 0<(jac f y).det := (hU h).2
    have unit : IsUnit (jac f y) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr p.ne')
    let J:=fderiv ℝ f y
    have act : (jac f y).mulVec=J := funext (mat_action _ _)
    exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
      act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv,rfl⟩
  obtain ⟨L,hL⟩:=equiv z member
  have strict : HasStrictFDerivAt f (L : V →L[ℝ] V) z := hL ▸ s.hasStrictFDerivAt (by decide)
  let e:=(strict.toPartialHomeomorph f).restrOpen U op
  have atz : z∈e.source := ⟨strict.mem_toPartialHomeomorph_source,member⟩
  have reg (x) (hx : x∈e.target) : ContDiffAt ℝ ∞ e.symm x := by
    have h:=(e.map_target hx).2
    obtain ⟨B,hb⟩:=equiv _ h
    exact e.contDiffAt_symm hx (f₀':=B) (hb.symm ▸ ((hU h).1.differentiableAt (by decide)).hasFDerivAt) (hU h).1
  let c : Chart := {
    source:=e.source,target:=e.target,openSource:=e.open_source,openTarget:=e.open_target
    base:=⟨z⟩,hasBase:=atz,place:=fun x=>⟨f x.coords⟩,inverse:=fun x=>⟨e.symm x.coords⟩
    mapsTo:=fun _ h=>e.map_source h,inverseMapsTo:=fun _ h=>e.map_target h
    leftInv:=fun _ h=>congrArg Material.mk (e.left_inv h),rightInv:=fun _ h=>congrArg Current.mk (e.right_inv h)
    smooth:=fun _ h=>(hU h.2).1.contDiffWithinAt,smoothInverse:=fun x h=>(reg x h).contDiffWithinAt
    oriented:=fun _ h=>(hU h.2).2 }
  exact ⟨c,rfl,rfl⟩

/-- Invert the coordinate readings, retaining the original mark and the
actual inverse derivative on a neighborhood of the new coordinates. -/
theorem inverse_leaf_readings {f : V → V} {z : V} (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y)
    (pos : 0<(jac f z).det) :
    ∃ c : Chart,placed c c.base.coords=z ∧ c.base.coords=f z ∧
      ∀ᶠ y in 𝓝 c.base.coords,∀ A, fderiv ℝ f (placed c y) (fderiv ℝ (placed c) y A)=A := by
  obtain ⟨g,b,p⟩:=chart_of_positive_reading sm pos
  let c:=reciprocalChart g
  have mark : placed c c.base.coords=z := (congrArg Material.coords (g.leftInv _ g.hasBase)).trans b
  refine ⟨c,mark,by change placed g g.base.coords=f z;rw [p,b],?_⟩
  filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
  have dm:=chart_forward_inverse_matrix g hy
  rw [p] at dm
  intro A
  change fderiv ℝ f (inverseCoord g y) (fderiv ℝ (inverseCoord g) y A)=A
  rw [←mat_action,←mat_action,Matrix.mulVec_mulVec,dm,Matrix.one_mulVec]

/-- Composition of two actual chart placements at matched marks is again
an oriented chart placement on an open neighborhood of the original mark. -/
theorem compose_leaf_charts (c b : Chart) (matchMark : placed b b.base.coords=c.base.coords) :
    ∃ g : Chart,g.base.coords=b.base.coords ∧ placed g=placed c ∘ placed b := by
  have sb:=b.smooth.contDiffAt (b.openSource.mem_nhds b.hasBase)
  have cb : placed b b.base.coords∈c.source := matchMark ▸ c.hasBase
  have reg:=sb.continuousAt.tendsto.eventually (c.openSource.mem_nhds cb)
  have sm : ∀ᶠ y in 𝓝 b.base.coords,ContDiffAt ℝ ∞ (placed c ∘ placed b) y := by
    filter_upwards [b.openSource.mem_nhds b.hasBase,reg] with y hb hc
    exact (c.smooth.contDiffAt (c.openSource.mem_nhds hc)).comp y (b.smooth.contDiffAt (b.openSource.mem_nhds hb))
  apply chart_of_positive_reading sm
  rw [jac_comp (placed c) (placed b) b.base.coords ((c.smooth.contDiffAt (c.openSource.mem_nhds cb)).differentiableAt (by decide)) (sb.differentiableAt (by decide)),Matrix.det_mul]
  exact mul_pos (c.oriented _ cb) (b.oriented _ b.hasBase)
end
end Ericksen.OneTwist
