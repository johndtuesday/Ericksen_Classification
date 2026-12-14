import Ericksen.RotationGermLimit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix Compatibility

/-- The measured material columns are the derivatives of the actual inverse
on the spatial columns. The normalization radius drops out at the mark. -/
theorem radius_material_column {d : V} (f : BasedFrame d) (r : ℝ) (i : Fin 3) :
    (radiusRulers f r 0).2.2.1 i=fderiv ℝ (inverseCoord f.chart) f.point ((radiusRulers f r 0).2.1 i) := by
  have df := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds
    (f.chart.mapsTo _ f.chart.hasBase))).differentiableAt (by simp)
  funext j
  simp only [radiusRulers,chartReading,smul_zero,add_zero,velocity,along]
  exact DFunLike.congr_fun (hasFDerivAt_pi'.mp df.hasFDerivAt j).fderiv _

/-- The two physical velocities have identical coefficients in the two
measured rulers whenever the forward generator equation holds at the mark. -/
theorem paired_mark_columns {d : V} (f : BasedFrame d) (r : ℝ) (s t : Generator 0) (u : V)
    (push : fderiv ℝ (placed f.chart) f.chart.base.coords (s.field f.chart.base.coords)=t.field f.point)
    (mat : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f r 0).2.2.1 i) :
    t.field f.point=∑ i,u i • (radiusRulers f r 0).2.1 i := by
  let c := f.chart
  have mem := c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have left : placed c ∘ inverseCoord c =ᶠ[𝓝 f.point] id := Filter.mem_of_superset
    (c.openTarget.mem_nhds mem) fun z hz => congrArg Current.coords (c.rightInv _ hz)
  have df := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).differentiableAt (by simp)
  have di := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).differentiableAt (by simp)
  have chain := left.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ (placed c) (inverseCoord c f.point) by rw [base]; exact df) di,
    base,fderiv_id] at chain
  rw [←push,mat,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,radius_material_column]
  exact congrArg (u i • ·) (DFunLike.congr_fun chain _)

/-- Remeasuring a realized inverse ruler at the origin recovers its two
director frames, including the material directions, with their signs. -/
theorem realized_mark_columns {d : V} (pos : ∀ i,0<d i) (f : BasedFrame d) {T : V → RulerData}
    (at0 : f.point=0) (inv : inverseCoord f.chart=inverseProjection ∘ T)
    (ax : f.axes=stateAxes d ∘ T) (law : spatialLaw (cartesianRate d) T 0) :
    (radiusRulers f 1 0).2.1=(T 0).2.1 ∧ (radiusRulers f 1 0).2.2.1=(T 0).2.2.1 := by
  have sp : (radiusRulers f 1 0).2.1=(T 0).2.1 := by
    funext i j
    simp only [radiusRulers,chartReading,smul_zero,add_zero,at0,eigenFrame,ax,Function.comp_apply,stateAxes]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos i)).ne'
  have gr : gram (T 0).2.1 d := by
    rw [←sp]
    have fr := f.frame.self_of_nhds
    simpa [radiusRulers,chartReading] using (chart_grams f.chart d pos f.axes
      (f.chart.mapsTo _ f.chart.hasBase) fr.2.1 fr.2.2.1).1
  refine ⟨sp,funext fun i => ?_⟩
  rw [radius_material_column,at0,inv,sp,(inverseProjection.hasFDerivAt.comp 0
    (derivative_of_spatialLaw law)).fderiv,ContinuousLinearMap.comp_apply,
    cartesianDifferential_director d (fun i => (pos i).ne') _ gr i]
  rfl

/-- Recentring a pure rotation at any point and changing the length unit
preserves zero axial pitch. -/
theorem radius_generator_pitch (s : Generator 0) (p : V) (r : ℝ) (pure : dot s.spin s.translation=0) :
    dot s.spin (radiusGenerator s p r).translation=0 := by
  change dotProduct s.spin (r⁻¹ • s.field p)=0
  simp only [Generator.field,zero_smul,zero_add,dotProduct_smul,dotProduct_add,s.rotation_eq_cross,
    dot_self_cross,zero_add,show dotProduct s.spin s.translation=0 from pure,smul_zero]

end
end Ericksen.Plane
