import Ericksen.PhysicalSphereGermSpace
import Ericksen.ScaledMaterialPoleBall

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- A physical inverse ball at any length scale a with a B at most one.
The constant w depends only on the ordered spectrum. The missing value
B=0 allows every positive length scale. -/
theorem scaled_inverse_realizations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (f : BasedFrame d) (a : ℝ),0<a → a*‖brackets f.state‖≤1 →
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.point (a*w)) ∧ F =ᶠ[𝓝 f.point] inverseCoord f.chart ∧
        ∀ z∈ball f.point (a*w),∃ g : BasedFrame d,g.point=z ∧ inverseCoord g.chart=F := by
  obtain ⟨w,pw,balls⟩:=uniform_inverse_frame_patch d (isolated_both_rulers pos inj).1 pos inj 1 zero_le_one
  refine ⟨w,pw,fun f a pa hb=>?_⟩
  let h:=dilationFrame f a pa.ne'
  have bounded : ‖brackets h.state‖≤1:=by
    change ‖brackets (dilationFrame f a pa.ne').state‖≤1
    rwa [dilationFrame_brackets,norm_smul,Real.norm_of_nonneg pa.le]
  obtain ⟨P⟩:=balls h bounded
  let F:=fun y : V=>a • P.inverse (a⁻¹ • y)
  have mark : h.point=a⁻¹ • f.point:=dilationFrame_point f pa.ne'
  have into (z : V) (hz : z∈ball f.point (a*w)) : a⁻¹ • z∈ball h.point w:=by
    rw [mark,mem_ball,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pa).le,←div_eq_inv_mul]
    exact (div_lt_iff₀ pa).mpr (by simpa [mem_ball,dist_eq_norm,mul_comm] using hz)
  have good (z : V) (hz : z∈ball f.point (a*w)) : AnalyticAt ℝ F z:=
    ((dilationEquiv a pa.ne').toContinuousLinearMap.analyticAt _).comp
      ((P.analytic _ (into z hz)).comp ((dilationEquiv a⁻¹ (inv_ne_zero pa.ne')).toContinuousLinearMap.analyticAt z))
  have toward : Tendsto (fun z : V=>a⁻¹ • z) (𝓝 f.point) (𝓝 h.point):=by
    rw [mark];exact (continuous_const.smul continuous_id).continuousAt.tendsto
  have agree : F =ᶠ[𝓝 f.point] inverseCoord f.chart:=by
    filter_upwards [toward.eventually P.agrees] with z hz
    change a • P.inverse (a⁻¹ • z)=_;rw [hz]
    change a • a⁻¹ • inverseCoord f.chart (a • a⁻¹ • z)=_
    rw [smul_inv_smul₀ pa.ne',smul_inv_smul₀ pa.ne']
  refine ⟨F,good,agree,fun z hz=>?_⟩
  obtain ⟨k,pt,_,_,inv,_,_⟩:=P.frame_at pw (into z hz)
  refine ⟨dilationFrame k a⁻¹ (inv_ne_zero pa.ne'),?_,?_⟩
  · rw [dilationFrame_point,inv_inv,pt,smul_inv_smul₀ pa.ne']
  · funext y
    change (a⁻¹)⁻¹ • inverseCoord k.chart (a⁻¹ • y)=_
    rw [inv_inv,inv]

/-- Matching continues on a connected inverse ball and is inherited by
every original-spectrum chart with that same inverse and a mark in the ball. -/
theorem matching_on_inverse_ball {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (D Y : Generator 1) (r : ℝ) (pr : 0<r) (F : V → V)
    (an : AnalyticOnNhd ℝ F (ball f.point r)) (agree : F =ᶠ[𝓝 f.point] inverseCoord f.chart)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∀ g : BasedFrame d,g.point∈ball f.point r → inverseCoord g.chart=F →
      ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y (D.field y)=Y.field (placed g.chart y) := by
  obtain ⟨h,ch,src,_,_,_,push⟩:=reciprocal_physical_seed pos inj f D Y law
  have fw : placed h.chart=inverseCoord f.chart:=by rw [ch];rfl
  have moves:=polar_ball_match h Y D (convex_ball f.point r).isPreconnected (src.symm ▸ mem_ball_self pr)
    F an (by rw [src,fw];exact agree) push
  intro g inside inv
  have germ : ∀ᶠ z in 𝓝 g.point,fderiv ℝ (inverseCoord g.chart) z (Y.field z)=D.field (inverseCoord g.chart z):=by
    rw [inv];exact Filter.mem_of_superset (isOpen_ball.mem_nhds inside) moves
  have back:=alignment_inverse_match (reciprocalChart g.chart) Y D germ
  rw [(reciprocal_mark_volume g.chart g.inc.1).1] at back
  exact back

/-- A section through any physical sphere germ on every cap of radius
a w with a B at most one. Neither the translation nor the rotation part
of either generator enters the constant. -/
theorem scaled_physical_cap_sections {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1) (z : realizedSphereInverses d D Y) (f : BasedFrame d),
      realizesSphereInverse D Y z.val f → ∀ a : ℝ,0<a → a*‖brackets f.state‖≤1 →
      ∃ s : 𝕊 → realizedSphereInverses d D Y,ContinuousOn s (ball z.val.base (a*w)) ∧ s z.val.base=z ∧
        ∀ x∈ball z.val.base (a*w),inverseSphereProjection d D Y (s x)=x := by
  classical
  obtain ⟨w,pw,balls⟩:=scaled_inverse_realizations pos inj
  refine ⟨w,pw,fun D Y z f rep a pa hb=>?_⟩
  obtain ⟨F,an,agree,each⟩:=balls f a pa hb
  have matchG:=matching_on_inverse_ball pos inj f D Y _ (mul_pos pa pw) F an agree rep.2.2
  rw [rep.1] at an agree each matchG
  have seed:=sheet_eq z.val F (an _ (mem_ball_self (mul_pos pa pw))) (rep.2.1.trans agree.germ_eq.symm)
  let B := ball z.val.base (a*w)
  have real (x : 𝕊) (hx : x∈B) : sheet (mark:=(Subtype.val : 𝕊 → V)) F x∈realizedSphereInverses d D Y:=by
    obtain ⟨g,pt,inv⟩:=each x.val hx
    exact ⟨g,by simpa only [sheet_base] using pt,((sheet_graph F (an _ hx) (inverseCoord g.chart) univ).mpr
      ⟨mem_univ _,EventuallyEq.of_eq inv.symm⟩).2,matchG g (pt ▸ hx) inv⟩
  let s (x : 𝕊) : realizedSphereInverses d D Y:=if h : x∈B then ⟨sheet F x,real x h⟩ else z
  have value (x : 𝕊) (hx : x∈B) : (s x).val=sheet F x:=by simp only [s,dif_pos hx]
  refine ⟨s,?_,Subtype.ext ((value _ (mem_ball_self (mul_pos pa pw))).trans seed),fun x hx=>?_⟩
  · intro x hx;apply IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    exact (((sheet_continuousOn (mark:=(Subtype.val : 𝕊 → V)) continuous_subtype_val F).mono
      (fun x hx=>an _ hx)).congr value) x hx
  · change (s x).val.base=x;rw [value x hx,sheet_base]
end
end Ericksen.Plane.Dilation
