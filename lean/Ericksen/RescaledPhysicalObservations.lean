import Ericksen.EntireRulerObservation
import Ericksen.EntireSpiralObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At any positive zoom scale, a bound for scale times the actual brackets puts
the full recentered state in a compact band, supplies its Cartesian equations, and
identifies its tensor observation with the actual inverse strain as a germ. -/
theorem rescaled_frame_observation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : BasedFrame d)
    (δ M : ℝ) (pd : 0<δ) (bound : δ*‖brackets g.state‖≤M) :
    let S:=chartReading g.chart d g.axes δ g.point
    S 0∈boundedBasedData d M ∧ (∀ᶠ v in 𝓝 (0:V),spatialLaw (cartesianRate d) S v) ∧
      (fun v=>inverseStrain (inverseCoord g.chart) (g.point+δ • v)) =ᶠ[𝓝 (0:V)] Frame.stateStrain d ∘ S := by
  intro S
  obtain ⟨P,b,sub,sp,h⟩:=g.system pos inj
  obtain ⟨aa,cc⟩:=chart_grams g.chart d pos g.axes (sub b) (sp _ b).1 (sp _ b).2
  have state : (S 0).1=dilation δ g.state:=by simp [S,chartReading,BasedFrame.state]
  have sz : ‖brackets (dilation δ g.state)‖≤M:=by simpa only [(block_dilation ..).1,norm_smul,Real.norm_of_nonneg pd.le] using bound
  have cont : Continuous (fun v : V=>g.point+δ • v):=continuous_const.add (continuous_const.smul continuous_id)
  have inside : ∀ᶠ v : V in 𝓝 (0:V),g.point+δ • v∈P:=cont.continuousAt.eventually (by simpa using h.op.mem_nhds b)
  have law:=inside.mono fun v hv=>chartReading_equation g.chart d pos g.axes sub h sp g.point pd.ne' hv
  refine ⟨⟨⟨state ▸ scaledStates_dilate (h.state_mem_scaled b) pd,state ▸ sz⟩,?_,?_,?_⟩,law,?_⟩
  · simpa [S,chartReading] using aa
  · simpa [S,chartReading] using cc
  · change (S 0).2.2.2=0;simp [S,chartReading]
  · filter_upwards [inside,law] with v hv hl
    have dif : DifferentiableAt ℝ (inverseCoord g.chart) (undilate g.point δ v):=
      (g.chart.smoothInverse.contDiffAt (g.chart.openTarget.mem_nhds (sub hv))).differentiableAt (by simp)
    have jm : inverseMatrix d (S v)=jac (inverseCoord g.chart) (g.point+δ • v):=by
      rw [measured_inverse_matrix hl]
      exact congrArg (fun L : V →L[ℝ] V=>fun i j=>L (basisVector j) i)
        (zoomMap_derivative g.point (inverseCoord g.chart g.point) pd.ne' dif)
    simp only [Function.comp_apply,inverseStrain,Frame.stateStrain,jm]

/-- An exhausting sequence of genuine physical tensor fields, locally read on
each fixed zoom ball from inverse charts with scaled brackets at most M, has an
entire analytic tensor limit along a common refinement of the sequence filter.
This only asks for chart germs; globally injective placements are unnecessary. -/
theorem entire_physical_zoom_strain {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) (M : ℝ) (pm : 0≤M) (T : ℕ→V→Mat)
    (exh : ∀ x R,∀ᶠ n in atTop,∀ z∈ball (0:V) R,∀ i j,AnalyticAt ℝ (fun v=>T n (x+v) i j) z)
    (rep : ∀ x : V,∀ᶠ n in atTop,∃ g : BasedFrame d,δ n*‖brackets g.state‖≤M ∧
      (fun v=>T n (x+v)) =ᶠ[𝓝 (0:V)] fun v=>inverseStrain (inverseCoord g.chart) (g.point+δ n • v)) :
    ∃ A : V→Mat,(∀ x i j,AnalyticAt ℝ (fun z=>A z i j) x) ∧
      ∀ x i j,Tendsto (fun n=>T n x i j) (bracketZoomFilter : Filter ℕ) (𝓝 (A x i j)) := by
  let F (x : V) (i j : Fin 3):=limUnder (bracketZoomFilter : Filter ℕ) (fun n=>T n x i j)
  have all (i j : Fin 3) : AnalyticOnNhd ℝ (fun x=>F x i j) univ ∧
      ∀ x,Tendsto (fun n=>T n x i j) (bracketZoomFilter : Filter ℕ) (𝓝 (F x i j)):=by
    apply entire_ruler_observation d (boundedBasedData d M) (compact_boundedBasedData d (isolated_both_rulers pos inj).1 pm)
      (fun X=>Frame.stateStrain d X i j) (strain_entries_analytic d i j).1 _ (fun x R=>(exh x R).mono fun n h z hz=>h _ hz i j)
    intro x
    filter_upwards [rep x] with n hn
    obtain ⟨g,bd,eq⟩:=hn
    obtain ⟨mem,law,read⟩:=rescaled_frame_observation pos inj g (δ n) M (pd n) bd
    exact ⟨_,mem,law,(eq.trans read).fun_comp (fun B : Mat=>B i j)⟩
  exact ⟨F,fun x i j=>(all i j).1 x trivial,fun x i j=>(all i j).2 x⟩

end
end Ericksen.Plane.Dilation
