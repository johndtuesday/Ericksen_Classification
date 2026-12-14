import Ericksen.ExteriorTrackedMeridian
import Ericksen.MeridianAccessibility
import Mathlib.Topology.Order.ProjIcc

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame AmbientGerm unitInterval

/-- The Cartesian mark of a target meridian label. -/
def meridianMark {t q x} (m : PhysicalMeridian t q x) {r : ℝ} (u : Domain r) : V :=
  m.atCoord (u.val 0) (u.val 1)

theorem meridianMark_continuous {t q x} (m : PhysicalMeridian t q x) (r : ℝ) :
    Continuous (meridianMark m (r:=r)) := by
  unfold meridianMark PhysicalMeridian.atCoord
  have coord (i : Fin 2) : Continuous (fun u : Domain r=>u.val i):=(continuous_apply i).comp continuous_subtype_val
  exact ((continuous_const.add ((coord 0).smul continuous_const)).add ((coord 1).smul continuous_const))

/-- The label of the original physical chart. -/
def meridianBase {t q x} (m : PhysicalMeridian t q x) {r : ℝ} (hr : r<m.radius) : Domain r :=
  ⟨![m.radius,0],hr⟩

theorem meridianMark_base {t q x} (m : PhysicalMeridian t q x) {r : ℝ} (hr : r<m.radius) :
    meridianMark m (meridianBase m hr)=x := by
  simpa [meridianMark,meridianBase,PhysicalMeridian.atCoord] using m.based.symm

/-- The target point, fixed pair of motions, both original longitudinal
force slopes, and the full ambient inverse germ belong to the very same frame. -/
def PhysicallyRepresented {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (k : AmbientGerm (meridianMark m (r:=r))) : Prop :=
  ∃ h : BasedFrame d,h.point=meridianMark m k.base ∧ forwardMatch h s t ∧
    forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
    forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
    k∈graph (inverseCoord h.chart) univ

/-- Every continuous based path in the target exterior has a continuous lift of
full ambient inverse germs, with an actual slope-preserving frame at its end. -/
theorem physical_path_lift {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius)
    (γ : C(I,Domain r)) (beginγ : γ 0=meridianBase m base) :
    ∃ L : C(I,AmbientGerm (meridianMark m (r:=r))),
      L 0=sheet (inverseCoord g.chart) (meridianBase m base) ∧
      (∀ u : I,(L u).base=γ u) ∧ PhysicallyRepresented g s t m (L 1) := by
  let p (v : ℝ):=γ (projIcc 0 1 zero_le_one v)
  have cp : Continuous p:=γ.continuous.comp continuous_projIcc
  have onI (v : I) : p v=γ v:=by simp [p]
  have p0 : p 0=meridianBase m base:=(onI 0).trans beginγ
  obtain ⟨L,B,rL,bounds⟩:=compact_radial_band γ
  have pL : 0<L:=hr.trans_lt rL
  have lowhigh : L≤B:=(bounds 0).1.trans (bounds 0).2
  obtain ⟨b,pb,boxes⟩:=uniform_inverse_frame_patch d iso pos inj ‖brackets g.state‖ (norm_nonneg _)
  obtain ⟨P⟩:=boxes g le_rfl
  let D:=2*‖m.basis (basisVector 0)‖+‖m.basis (basisVector 1)‖
  have nd : 0≤D:=by dsimp [D]; positivity
  obtain ⟨R,pR,bR⟩:=exists_between (lt_min (show 0<L/4 by positivity) (div_pos pb (show 0<D+1 by linarith)))
  have small : R*(D+1)<b:=(lt_div_iff₀ (show 0<D+1 by linarith)).mp (bR.trans_le (min_le_right ..))
  have thin : R<L/4:=bR.trans_le (min_le_left ..)
  have margin : L/2+2*R≤L:=by linarith only [thin]
  let c : CircleGeometry:=⟨s,t,q,spin,axis,L/2,B,half_pos pL,(half_le_self pL.le).trans lowhigh,R,pR,
    forceSlope (placed g.chart) s g.chart.base.coords,forceSlope (inverseCoord g.chart) t g.point⟩
  let o (v : ℝ):=m.atCoord ((p v).val 0-R) ((p v).val 1)
  have coord (i : Fin 2) : Continuous (fun v=>(p v).val i):=(continuous_apply i).comp (continuous_subtype_val.comp cp)
  have co : Continuous o := by unfold o PhysicalMeridian.atCoord; fun_prop (disch := apply coord)
  have circle (v : ℝ) : meridianMark m (p v)∈meridianCenters m.basis c.radius (o v):=m.on_circle pR _ _
  have band (v) (hv : v∈Icc (0:ℝ) 1) : admissibleMeridian c m.basis (o v):=by
    have bound:=bounds (⟨v,hv⟩:I)
    rw [←onI] at bound
    exact fun y hy=>m.circle_in_band (R:=R) (z:=(p v).val 1) (half_pos pL) (margin.trans bound.1) bound.2 hy
  have m0 : meridianMark m (p 0)=g.point:=p0 ▸ meridianMark_base m base
  have o0 : o 0=m.atCoord (m.radius-R) 0:=by simp [o,p0,meridianBase]
  have actual : c.Realized g:=⟨(band 0 ⟨le_rfl,zero_le_one⟩ g.point ((congrArg (fun y : V=>y∈meridianCenters m.basis c.radius (o 0)) m0).mp (circle 0))).2,push,rfl,rfl⟩
  have initial (y) (hy : y∈meridianCenters m.basis c.radius (o 0)) : realizedInverseAt d c P.inverse y:=by
    have withinBand:=(band 0 ⟨le_rfl,zero_le_one⟩ y hy).2
    rw [o0] at hy
    have bound:=m.initial_distance hy
    have within : y∈ball g.point b:=bound.trans_lt (by change R*D<b; nlinarith only [small,pR])
    obtain ⟨h,mark,_,_,inv,_,_,real⟩:=P.realized_at pb c actual within withinBand
    exact ⟨h,mark,real,Filter.EventuallyEq.of_eq inv⟩
  have seed : AnalyticAt ℝ P.inverse (meridianMark m (p 0)):=by rw [m0]; exact P.analytic _ (mem_ball_self pb)
  obtain ⟨T,start,tracks,H,finish,an,h,point,real,eq⟩:=tracked_meridian_path (meridianMark_continuous m r) p cp
    d iso pos inj c m.basis m.axial o co.continuousOn band (fun v _=>circle v) P.inverse seed initial
  refine ⟨T,start.trans ((sheets_agree seed (by rw [m0]; exact P.agrees)).trans (congrArg _ p0)),
    fun v=>(tracks v).trans (onI v),?_⟩
  rw [finish]
  exact ⟨h,by simpa only [sheet_base] using point,real.push,real.forward,real.inverse,
    (sheet_graph H an _ univ).mpr ⟨mem_univ _,eq.symm⟩⟩

end
end Ericksen.Plane.ScrewExterior
