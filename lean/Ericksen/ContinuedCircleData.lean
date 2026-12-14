import Ericksen.InversePatchMotion
import Ericksen.CenteredBallGluing

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- The target strain-divergence reading of the original target generator, and the
inverse force slope, retain the original forward and inverse material readings
throughout the physical ball. -/
theorem InverseFramePatch.slopes {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    (s t : Generator 0) (push : ∀ᶠ x in 𝓝 g.chart.base.coords,
      fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x)) {y} (hy : y∈ball g.point r) :
    dot (divergence (inverseStrain p.inverse) y) (t.field y)=forceSlope (placed g.chart) s g.chart.base.coords ∧
    forceSlope p.inverse t y=forceSlope (inverseCoord g.chart) t g.point := by
  have an : AnalyticOnNhd ℝ (fun z => dot (divergence (inverseStrain p.inverse) z) (t.field z)) (ball g.point r) := by
    intro z hz
    have div (i : Fin 3) : AnalyticAt ℝ (fun w => divergence (inverseStrain p.inverse) w i) z :=
      Finset.univ.analyticAt_sum fun j _ => ((ContinuousLinearMap.apply ℝ ℝ (basisVector j : V)).analyticAt _).comp
        (inverse_stress_analytic (p.analytic z hz) i j).1.fderiv
    have ta : AnalyticAt ℝ t.field z := by
      have e : t.field=fun w => t.rotation w+t.translation := by funext w; simp [Generator.field]
      rw [e]; exact (t.rotation.analyticAt _).add analyticAt_const
    exact Finset.univ.analyticAt_sum fun i _ => (div i).mul (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp ta)
  constructor
  · apply an.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => forceSlope (placed g.chart) s g.chart.base.coords)
      analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self pr) _ hy
    filter_upwards [eventually_eventually_nhds.mpr p.strain_germ,forward_slope_in_target g s t push] with z st he
    exact (congrArg (fun v => dot v (t.field z)) (divergence_of_germ st)).trans he
  · let c := g.chart
    have ht := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
    have df : ∀ᶠ z in 𝓝 g.point,DifferentiableAt ℝ (inverseCoord c) z := Filter.mem_of_superset ht
      (fun z hz => (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp))
    obtain ⟨_,q,_,hq⟩ := metric_pressures_of_incompressible c g.inc
    have flat := forceSlope_germ t s (inverseCoord c) ((c.smoothInverse.contDiffAt ht).of_le (by decide))
      (df.and (inverse_push_germ c s t push)) hq
    have a : AnalyticOnNhd ℝ (forceSlope p.inverse t) (ball g.point r) := fun z hz => analytic_force_slope (p.analytic z hz) t
    apply a.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => forceSlope (inverseCoord c) t g.point)
      analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self pr) _ hy
    filter_upwards [eventually_eventually_nhds.mpr p.agrees,flat] with z eq h
    exact (forceSlope_of_germ eq t).trans h

/-- Every mark of the developed ball lying in the prescribed radial band has a
realized frame for the very same circle geometry, both slopes and generators. -/
theorem InverseFramePatch.realized_at {d r} {g : BasedFrame d} (p : InverseFramePatch g r) (pr : 0<r)
    (c : CircleGeometry) (actual : c.Realized g) {y} (hy : y∈ball g.point r)
    (band : orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2)) :
    ∃ h : BasedFrame d,h.point=y ∧ h.chart.base.coords=p.inverse y ∧ h.chart.target⊆ball g.point r ∧
      inverseCoord h.chart=p.inverse ∧ h.axes=p.axes ∧ AnalyticOnNhd ℝ (placed h.chart) h.chart.source ∧ c.Realized h := by
  obtain ⟨h,mark,src,sub,inv,axes,an⟩ := p.frame_at pr hy
  have motion := p.motion pr c.source c.target actual.push
  have fwd := forward_motion_of_inverse h.chart c.source c.target (fun z hz => inv ▸ motion z (sub hz))
  have forward : ∀ᶠ z in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) z (c.source.field z)=c.target.field (placed h.chart z) :=
    Filter.mem_of_superset (h.chart.openSource.mem_nhds h.chart.hasBase) fwd
  have slopes := p.slopes pr c.source c.target actual.push hy
  have st : spatialB h.chart =ᶠ[𝓝 h.point] inverseStrain p.inverse := by
    rw [←inv]; exact (inverse_strain_germ h.chart h.inc.1).mono fun _ e => e.2.symm
  have q := (forward_slope_in_target h c.source c.target forward).self_of_nhds
  change dot (divergence (spatialB h.chart) h.point) (c.target.field h.point)=_ at q
  rw [divergence_of_germ st,mark] at q
  refine ⟨h,mark,src,sub,inv,axes,an,mark ▸ band,forward,q.symm.trans (slopes.1.trans actual.forward),?_⟩
  rw [mark,inv]; exact slopes.2.trans actual.inverse

/-- Uniform coherent continuation from bounded realized centers. A single radius
is chosen before all center families and collars. Each center agrees with the old
inverse on its own germ. A continuous choice of center within that radius glues
the actual developments, and each new in-band point admits a realized physical
chart whose inverse agrees locally with the glued placement. -/
theorem uniform_realized_collar (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) :
    ∃ r>0, ∀ (c : CircleGeometry) (C U : Set V) (f : C → BasedFrame d) (old : V → V),
    (∀ a, (f a).point=a.val ∧ c.Realized (f a) ∧ ‖brackets (f a).state‖≤M ∧
      inverseCoord (f a).chart =ᶠ[𝓝 a.val] old) →
    IsOpen U → ∀ π : V → V, ContinuousOn π U → MapsTo π U C → (∀ y∈U,y∈ball (π y) r) →
    ∃ H : V → V, AnalyticOnNhd ℝ H U ∧ (∀ y∈U,π y=y → H =ᶠ[𝓝 y] old) ∧
      ∀ y∈U,orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2) →
      ∃ h : BasedFrame d,h.point=y ∧ c.Realized h ∧ inverseCoord h.chart =ᶠ[𝓝 y] H := by
  classical
  obtain ⟨r,pr,uniform⟩ := uniform_inverse_frame_patch d iso pos inj M hm
  refine ⟨r,pr,?_⟩; intro c C U f old actual op π ct maps tube
  let P (a : C) := (uniform (f a) (actual a).2.2.1).some
  let F (a : V) := if h : a∈C then (P ⟨a,h⟩).inverse else old
  have atCenter (a : C) : F a=(P a).inverse := dif_pos a.property
  have af (a : V) (h : a∈C) : AnalyticOnNhd ℝ (F a) (ball a r) := by
    let b : C := ⟨a,h⟩
    change AnalyticOnNhd ℝ (F b.val) (ball b.val r)
    rw [atCenter b,←(actual b).1]; exact (P b).analytic
  have seed (a : V) (h : a∈C) : F a =ᶠ[𝓝 a] old := by
    let b : C := ⟨a,h⟩
    rw [atCenter b]; exact ((actual b).1 ▸ (P b).agrees).trans (actual b).2.2.2
  obtain ⟨reg,localEq,agree⟩ := glue_centered_balls pr F old af seed op π ct maps tube
  refine ⟨_,reg,agree,?_⟩; intro y hy band
  let a : C := ⟨π y,maps hy⟩
  have byMem : y∈ball (f a).point r := by rw [(actual a).1]; exact tube y hy
  obtain ⟨h,mark,_,_,inv,_,_,real⟩ := (P a).realized_at pr c (actual a).2.1 byMem band
  refine ⟨h,mark,real,?_⟩; rw [inv,←atCenter a]; exact (localEq y hy).symm

end
end Ericksen.Plane
