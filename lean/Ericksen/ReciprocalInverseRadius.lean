import Ericksen.MatchedPoleBalls

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- At any scale a with a B at most one, the forward placement has a
physical analytic source ball of radius a times a spectrum-only constant. -/
theorem scaled_forward_realizations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (f : BasedFrame d) (a : ℝ),0<a → a*‖brackets f.state‖≤1 →
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.chart.base.coords (a*w)) ∧ F =ᶠ[𝓝 f.chart.base.coords] placed f.chart ∧
      ∀ y∈ball f.chart.base.coords (a*w),∃ h : BasedFrame d,h.chart.base.coords=y ∧ placed h.chart=F := by
  obtain ⟨w,pw,balls⟩:=material_uniform_placement_ball pos inj (by norm_num : 0≤(1:ℝ))
  refine ⟨w,pw,fun f a pa small=>?_⟩
  let g:=dilationFrame f a pa.ne'
  have bounded : ‖brackets g.state‖≤1 := by
    change ‖brackets (dilationFrame f a pa.ne').state‖≤1
    rwa [dilationFrame_brackets,norm_smul,Real.norm_of_nonneg pa.le]
  obtain ⟨P⟩:=balls g bounded
  let F:=fun y : V=>a • P.forward (a⁻¹ • y)
  have into (y : V) (hy : y∈ball f.chart.base.coords (a*w)) : a⁻¹ • y∈ball g.chart.base.coords w := by
    change dist (a⁻¹ • y) (a⁻¹ • f.chart.base.coords)<w
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pa).le,←div_eq_inv_mul]
    apply (div_lt_iff₀ pa).mpr
    simpa [mem_ball,dist_eq_norm,mul_comm] using hy
  have agree : F =ᶠ[𝓝 f.chart.base.coords] placed f.chart := by
    have ct : Continuous (fun y : V=>a⁻¹ • y):=continuous_const.smul continuous_id
    have atG : Tendsto (fun y : V=>a⁻¹ • y) (𝓝 f.chart.base.coords) (𝓝 g.chart.base.coords):=ct.continuousAt.tendsto
    filter_upwards [atG.eventually P.agrees] with y hy
    change a • P.forward (a⁻¹ • y)=_;rw [hy]
    change a • a⁻¹ • placed f.chart (a • a⁻¹ • y)=_;rw [smul_inv_smul₀ pa.ne',smul_inv_smul₀ pa.ne']
  have reg (y : V) (hy : y∈ball f.chart.base.coords (a*w)) : AnalyticAt ℝ F y := by
    have scale : AnalyticAt ℝ (fun z : V=>a⁻¹ • z) y := (dilationEquiv a⁻¹ (inv_ne_zero pa.ne')).toContinuousLinearMap.analyticAt y
    exact ((dilationEquiv a pa.ne').toContinuousLinearMap.analyticAt _).comp ((P.analytic _ (into y hy)).comp scale)
  refine ⟨F,reg,agree,?_⟩
  intro y hy
  obtain ⟨k,m,_,fw⟩:=material_ball_frame_at pos inj P pw (into y hy)
  refine ⟨dilationFrame k a⁻¹ (inv_ne_zero pa.ne'),?_,?_⟩
  · change (a⁻¹)⁻¹ • k.chart.base.coords=y;rw [inv_inv,m,smul_inv_smul₀ pa.ne']
  · funext z;change (a⁻¹)⁻¹ • placed k.chart (a⁻¹ • z)=_;rw [inv_inv,fw]

/-- A reciprocal principal frame on the very same chart, in the opposite
ruler, controls continuation in the original spatial coordinates. Each
point of this ball realizes the same ambient inverse at the original spectrum. -/
theorem reciprocal_scaled_inverse_ball {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (f : BasedFrame d) (g : BasedFrame (fun i=>(d i)⁻¹)),g.chart=reciprocalChart f.chart →
      ∀ a : ℝ,0<a → a*‖brackets g.state‖≤1 →
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.point (a*w)) ∧ F =ᶠ[𝓝 f.point] inverseCoord f.chart ∧
        ∀ z∈ball f.point (a*w),∃ b : BasedFrame d,b.point=z ∧ inverseCoord b.chart=F := by
  let d' : V:=fun i=>(d i)⁻¹
  have pp : ∀ i,0<d' i:=fun i=>inv_pos.mpr (pos i)
  obtain ⟨w,pw,balls⟩:=scaled_forward_realizations pp (fun _ _ eq=>inj (inv_injective eq))
  refine ⟨w,pw,fun f g ch a pa small=>?_⟩
  obtain ⟨F,an,eq,each⟩:=balls g a pa small
  have seed : g.chart.base.coords=f.point:=by rw [ch];rfl
  have fw : placed g.chart=inverseCoord f.chart:=by rw [ch];rfl
  rw [seed,fw] at eq
  rw [seed] at an each
  refine ⟨F,an,eq,fun z hz=>?_⟩
  obtain ⟨k,pt,placedK⟩:=each z hz
  obtain ⟨b,chart⟩:=basedFrame_of_chart _ (reciprocal_equilibrium k pp) d inj
    (by simpa [d'] using reciprocal_spectral_germ k pp)
  have loc : b.point=k.chart.base.coords:=by
    change placed b.chart b.chart.base.coords=k.chart.base.coords
    rw [chart];exact (reciprocal_mark_volume k.chart k.inc.1).1
  exact ⟨b,loc.trans pt,by rw [chart];exact placedK⟩
end
end Ericksen.Plane.Dilation
