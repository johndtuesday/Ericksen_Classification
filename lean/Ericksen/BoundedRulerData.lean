import Ericksen.UniformAnalyticGerms

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local Compatibility

/-- Unit-scale data at a spatial mark whose bracket norm is at most M. -/
def boundedBasedData (d : Vec 3) (M : ℝ) : Set RulerData :=
  {s | s∈scaledStates d ∧ ‖brackets s‖≤M} ×ˢ
  ({A | gram A d} ×ˢ ({A | gram A (fun _ => 1)} ×ˢ {(0:V)}))

/-- Compactness of the whole bounded bracket band, including its zero fibre, with
both measured Gram matrices and the recentered inverse placement. -/
theorem compact_boundedBasedData (d : Vec 3) (iso : IsolatedBrackets d) {M : ℝ} (hm : 0≤M) :
    IsCompact (boundedBasedData d M) :=
  (compact_bracket_band d iso M hm).prod ((compact_gram_columns d).prod
    ((compact_gram_columns _).prod isCompact_singleton))

/-- Read the actual frame at physical scale one, without dividing by its bracket norm. -/
def BasedFrame.unitReadings {d} (g : BasedFrame d) := chartReading g.chart d g.axes 1 g.point

/-- At physical scale one the initial data belong to the compact band and the
actual readings solve the Cartesian system as germs, also at zero brackets. -/
theorem BasedFrame.unit_reading_germ {d} (g : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {M : ℝ} (hb : ‖brackets g.state‖≤M) :
    g.unitReadings 0∈boundedBasedData d M ∧
    ∀ᶠ y in 𝓝 (0:V), spatialLaw (cartesianRate d) g.unitReadings y := by
  obtain ⟨P,b,sub,sp,h⟩ := g.system pos inj
  obtain ⟨a,c⟩ := chart_grams g.chart d pos g.axes (sub b) (sp _ b).1 (sp _ b).2
  have state : (g.unitReadings 0).1=g.state := by
    funext i; simp [BasedFrame.unitReadings,chartReading,BasedFrame.state,dilation]
  constructor
  · refine ⟨⟨state ▸ h.state_mem_scaled b,state ▸ hb⟩,?_,?_,?_⟩
    · simpa [BasedFrame.unitReadings,chartReading] using a
    · simpa [BasedFrame.unitReadings,chartReading] using c
    · change (g.unitReadings 0).2.2.2=0; simp [BasedFrame.unitReadings,chartReading]
  · have ct : Continuous (fun x : V => g.point+(1:ℝ) • x) :=
      continuous_const.add (continuous_const.smul continuous_id)
    have near := ct.continuousAt (x := 0).tendsto.eventually (by simpa using h.op.mem_nhds b)
    exact near.mono (fun _ hz => chartReading_equation g.chart d pos g.axes sub h sp g.point one_ne_zero hz)

/-- One analytic Cartesian ruler radius in unscaled coordinates for all actual frames
in the bracket band at this spectrum. -/
theorem bounded_analytic_readings (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {M : ℝ} (hm : 0≤M) :
    ∃ r>0, ∀ g : BasedFrame d, ‖brackets g.state‖≤M → ∃ X : V → RulerData,
      AnalyticOnNhd ℝ X (ball 0 r) ∧ X =ᶠ[𝓝 0] g.unitReadings := by
  obtain ⟨r,pr,ext⟩ := compact_analytic_germ_radius (cartesianRate d) (cartesianArcLift d)
    (compact_boundedBasedData d iso hm)
  exact ⟨r,pr,fun g hb => let h := g.unit_reading_germ pos inj hb; ext _ h.1 h.2⟩

end
end Ericksen.Frame
