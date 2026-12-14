import Ericksen.BasedTwistedAxisFamily
import Ericksen.PlaneCylinder

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- An affine function of the first Cartesian coordinate with nonzero slope
and nonnegative values on an open region is strictly positive throughout. -/
theorem positive_radial_square {U : Set V} (op : IsOpen U) {α d : ℝ} (nz : α≠0)
    (nonneg : ∀ x∈U,0≤2*α*x 0+d) : ∀ x∈U,0<2*α*x 0+d := by
  intro x hx
  have p:=nonneg x hx
  by_contra! zero
  have vanish : 2*α*x 0+d=0:=le_antisymm zero p
  let ray (s:ℝ):V:=x-s • (α • basisVector 0)
  have cont : Continuous ray:=continuous_const.sub (continuous_id.smul continuous_const)
  have at0 : ray 0=x:=by simp [ray]
  have near : ∀ᶠ s in 𝓝 (0:ℝ),ray s∈U:=cont.continuousAt.eventually (at0.symm ▸ op.mem_nhds hx)
  obtain ⟨t,live,ht⟩:=(Filter.Eventually.and (near.filter_mono nhdsWithin_le_nhds) (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have e:=nonneg _ live
  have val : ray t 0=x 0-t*α:=by simp [ray,basisVector]
  rw [val] at e
  have loss:=mul_pos (show 0<t from ht) (sq_pos_of_ne_zero nz)
  nlinarith

/-- A single regular Family 1 seed on a connected open analytic region
continues throughout it in the original fixed poses. The squared target radius
is analytic across a hypothetical boundary and its nonzero slope excludes an
interior zero. The physical base point may be anywhere in the region. -/
theorem plane_cylinder_based_continuation {c : Chart} (g h : Motion) {α β γ d : ℝ}
    (nz : α*β≠0) {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) {v w : V}
    (sv : v∈U) (sw : w∈U) (mark : g.act w=c.base.coords)
    (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (pr : 0<2*α*v 0+d) (seed : ∀ᶠ t in 𝓝 v,placed c (g.act t)=h.act ((Family.planeCylinder α β γ d nz).current t)) :
    (∀ t∈U,0<2*α*t 0+d ∧ placed c (g.act t)=h.act ((Family.planeCylinder α β γ d nz).current t)) ∧
      listedFamily c (.planeCylinder α β γ d nz) := by
  let f:=Family.planeCylinder α β γ d nz
  let F:=h.undo ∘ placed c ∘ g.act
  have pose (m:Motion) (x:V) : AnalyticAt ℝ m.act x:=((Cartesian.linear m.Q).analyticAt _).add analyticAt_const
  have af (x:V) (hx:x∈U) : AnalyticAt ℝ F x:=
    (((Cartesian.linear h.Q.transpose).analyticAt _).comp (analyticAt_id.sub analyticAt_const)).comp ((an x hx).comp (pose g x))
  let rad (t:V):=(F t 0)^2+(F t 1)^2
  have ar : AnalyticOnNhd ℝ rad U:=fun x hx=>
    ((((ContinuousLinearMap.proj 0 : V→L[ℝ]ℝ).analyticAt _).comp (af x hx)).pow 2).add
      ((((ContinuousLinearMap.proj 1 : V→L[ℝ]ℝ).analyticAt _).comp (af x hx)).pow 2)
  have profile : AnalyticOnNhd ℝ (fun t:V=>2*α*t 0+d) U:=fun x _=>(analyticAt_const.mul ((ContinuousLinearMap.proj 0 : V→L[ℝ]ℝ).analyticAt x)).add analyticAt_const
  have law : rad =ᶠ[𝓝 v] fun t=>2*α*t 0+d:=by
    filter_upwards [seed,((continuous_const.mul (continuous_apply 0)).add continuous_const).continuousAt (lt_mem_nhds pr)] with t eq pos
    have back : F t=f.current t:=(congrArg h.undo eq).trans (h.undo_act _)
    dsimp only [rad];rw [back]
    let R:=Real.sqrt (2*α*t 0+d)
    change (R*Real.cos (β*t 1))^2+(R*Real.sin (β*t 1))^2=_
    have sq : R^2=2*α*t 0+d:=Real.sq_sqrt pos.le
    linear_combination R^2*(Real.sin_sq_add_cos_sq (β*t 1))+sq
  have everywhere:=ar.eqOn_of_preconnected_of_eventuallyEq profile conn sv law
  have pos:=positive_radial_square (d:=d) op (left_ne_zero_of_mul nz) (fun x hx=>by have e : rad x=2*α*x 0+d:=everywhere hx;rw [←e];dsimp [rad];positivity)
  have all:=regular_family_continuation c f g h conn sv (fun t ht=>pos t ht) an seed
  have sg : ContDiff ℝ 2 g.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  have gd : g.Q.det≠0:=by have e:=congrArg Matrix.det g.orthogonal;rw [det_mul,det_transpose,det_one] at e;intro z;simpa [z] using e
  refine ⟨fun t ht=>⟨pos t ht,all t ht⟩,listed_of_parameter_germ c f g h w mark sg.contDiffAt ?_
    (Filter.mem_of_superset (op.mem_nhds sw) fun t ht=>pos t ht)
    (Filter.mem_of_superset (op.mem_nhds sw) fun t ht=>all t ht)⟩
  change (jac g.act w).det≠0;rw [g.jac_act];exact gd
end
end Ericksen.Variable
