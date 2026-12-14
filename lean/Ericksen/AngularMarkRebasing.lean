import Ericksen.CalibratedRankObstruction
import Ericksen.MeridianRebasing

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- A normalized meridian mark supplies nearby marks on its own
Cartesian chart at the same spectrum, angular ratio and drift. -/
theorem realized_meridian_rebase {d : V} {G : P → P} {k : ℝ} {p : P} (m : RealizedMeridianMark d G k p) :
    ∀ᶠ q in 𝓝 p,∃ n : RealizedMeridianMark d G k q,n.drift=m.drift ∧ placed n.frame.chart=placed m.frame.chart := by
  let f := placed m.frame.chart
  have lim : Tendsto meridianEmbedding (𝓝 p) (𝓝 m.frame.chart.base.coords) := by
    rw [m.mark]; exact meridianEmbedding.continuous.continuousAt.tendsto
  have cf : ContinuousAt f m.frame.chart.base.coords := (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).continuousAt
  rw [m.mark] at cf
  have co (i : Fin 3) : ContinuousAt (fun v => f (meridianEmbedding v) i) p := (continuous_apply i).continuousAt.comp (f:=f ∘ meridianEmbedding) (cf.comp meridianEmbedding.continuous.continuousAt)
  filter_upwards [lim.eventually (based_meridian_rebase m.frame),lim.eventually (eventually_eventually_nhds.mpr m.rotation),
    lim.eventually (eventually_eventually_nhds.mpr m.dilation),m.agreement.eventuallyEq_nhds,
    ((co 0).pow 2 |>.add ((co 1).pow 2)).eventually (lt_mem_nhds m.offAxis)] with q reb rot dil eq pos
  obtain ⟨mem,b,chart,_⟩ := reb
  have same : placed b.chart=f := by rw [chart]; rfl
  have base : b.chart.base.coords=meridianEmbedding q := by rw [chart]; rfl
  let n : RealizedMeridianMark d G k q := {
    frame := b
    drift := m.drift
    mark := base
    offAxis := by rw [same]; exact pos
    rotation := by rw [base,same]; exact rot
    dilation := by rw [base,same]; exact dil
    agreement := by rw [same]; exact eq }
  exact ⟨n,rfl,same⟩

/-- The physical angular pressure and signed volume laws hold on a
one-dimensional neighborhood of one unit-meridian realization. -/
theorem one_meridian_angular_equations {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u)) :
    (∃ C : ℝ,angularNormOperator (meridianNormProfile G) =ᶠ[𝓝 u] fun _ => C) ∧
      ∀ᶠ t in 𝓝 u,HasDerivAt (meridianLatitude G) (1/(k*(Real.sqrt (meridianNormProfile G t))^3)) t := by
  have data (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) (n : RealizedMeridianMark d G k (unitMeridian t)) :
      (∃ C : ℝ,angularNormOperator (meridianNormProfile G) =ᶠ[𝓝 t] fun _ => C) ∧
      HasDerivAt (meridianLatitude G) (1/(k*(Real.sqrt (meridianNormProfile G t))^3)) t := by
    obtain ⟨v,hr,hv,atv⟩ := off_axis_spherical_parameters _ n.offAxis
    have a := (realized_angular_mark n v hr hv atv).some
    obtain ⟨reg,dy,pos,lat,⟨chart⟩⟩ := physical_mark_produces_chart a ht
    exact physical_angular_equations chart ht lat pos reg (dy.differentiableAt (by norm_num))
  have ct : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  refine ⟨(data u hu m).1,?_⟩
  filter_upwards [ct.continuousAt.eventually (realized_meridian_rebase m),isOpen_Ioo.mem_nhds hu] with t reb ht
  exact (data t ht reb.choose).2

end
end Ericksen.Plane
