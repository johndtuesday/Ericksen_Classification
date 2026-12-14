import Ericksen.MatchedPoleBalls

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- The common material radius at bracket bound one yields a radius
w/(1+B) for every actual frame, including B=0. Every point on the
restored ball has an actual original-spectrum chart with that placement. -/
theorem physical_bracket_scaled_ball {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ f : BasedFrame d,let R:=w/(1+‖brackets f.state‖)
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.chart.base.coords R) ∧ F =ᶠ[𝓝 f.chart.base.coords] placed f.chart ∧
      ∀ y∈ball f.chart.base.coords R,∃ h : BasedFrame d,h.chart.base.coords=y ∧ placed h.chart=F := by
  obtain ⟨w,pw,balls⟩:=material_uniform_placement_ball pos inj (by norm_num : 0≤(1:ℝ))
  refine ⟨w,pw,?_⟩;intro f R
  let B:=‖brackets f.state‖
  let a:=(1+B)⁻¹
  have plus : 0<1+B:=by dsimp [B];positivity
  have pa : 0<a:=inv_pos.mpr plus
  let g:=dilationFrame f a pa.ne'
  have bounded : ‖brackets g.state‖≤1 := by
    change ‖brackets (dilationFrame f a pa.ne').state‖≤1
    rw [dilationFrame_brackets,norm_smul,Real.norm_of_nonneg pa.le,←div_eq_inv_mul]
    exact (div_le_one plus).mpr (by dsimp [B];linarith)
  obtain ⟨P⟩:=balls g bounded
  let F:=fun y : V=>a • P.forward (a⁻¹ • y)
  have Rval : R=a*w:=by change w/(1+B)=_;rw [div_eq_inv_mul]
  have into (y : V) (hy : y∈ball f.chart.base.coords R) : a⁻¹ • y∈ball g.chart.base.coords w := by
    change dist (a⁻¹ • y) (a⁻¹ • f.chart.base.coords)<w
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pa).le,←div_eq_inv_mul]
    apply (div_lt_iff₀ pa).mpr
    simpa [mem_ball,dist_eq_norm,Rval,mul_comm] using hy
  have agree : F =ᶠ[𝓝 f.chart.base.coords] placed f.chart := by
    have ct : Continuous (fun y : V=>a⁻¹ • y):=continuous_const.smul continuous_id
    have atG : Tendsto (fun y : V=>a⁻¹ • y) (𝓝 f.chart.base.coords) (𝓝 g.chart.base.coords):=ct.continuousAt.tendsto
    filter_upwards [atG.eventually P.agrees] with y hy
    change a • P.forward (a⁻¹ • y)=_;rw [hy]
    change a • a⁻¹ • placed f.chart (a • a⁻¹ • y)=_;rw [smul_inv_smul₀ pa.ne',smul_inv_smul₀ pa.ne']
  have reg (y : V) (hy : y∈ball f.chart.base.coords R) : AnalyticAt ℝ F y := by
    have scale : AnalyticAt ℝ (fun z : V=>a⁻¹ • z) y := (dilationEquiv a⁻¹ (inv_ne_zero pa.ne')).toContinuousLinearMap.analyticAt y
    exact ((dilationEquiv a pa.ne').toContinuousLinearMap.analyticAt _).comp ((P.analytic _ (into y hy)).comp scale)
  refine ⟨F,reg,agree,?_⟩
  intro y hy
  obtain ⟨k,m,_,fw⟩:=material_ball_frame_at pos inj P pw (into y hy)
  refine ⟨dilationFrame k a⁻¹ (inv_ne_zero pa.ne'),?_,?_⟩
  · change (a⁻¹)⁻¹ • k.chart.base.coords=y;rw [inv_inv,m,smul_inv_smul₀ pa.ne']
  · funext z;change (a⁻¹)⁻¹ • placed k.chart (a⁻¹ • z)=_;rw [inv_inv,fw]

end
end Ericksen.Plane.Dilation
