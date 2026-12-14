import Ericksen.MeridianKillingKernel

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- Actual coefficients of the target motion read in this chart also expand
the source velocity in the material ruler, by inverse differential matching. -/
theorem chart_velocity_material_value {d : V} (f : BasedFrame d) (s t : Generator 0) (r : ℝ) (pr : 0 < r)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    s.field f.chart.base.coords = ∑ i,chartMeridianVelocity f t f.point i • (radiusRulers f r 0).2.2.1 i := by
  let X := radiusRulers f r 0
  have exp : ∑ i,chartMeridianVelocity f t f.point i • X.2.1 i = t.field f.point := by
    have h := ruler_expansion d X.2.1 (radius_ruler_mark f pr pos inj).2.1.2.1 (fun i => (pos i).ne') (t.field f.point)
    simpa [chartMeridianVelocity,X,radiusRulers,chartReading] using h
  have inv := (inverse_push_germ f.chart s t push).self_of_nhds
  have base : inverseCoord f.chart f.point=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  change fderiv ℝ (inverseCoord f.chart) f.point (t.field f.point)=s.field (inverseCoord f.chart f.point) at inv
  rw [base,←exp,map_sum] at inv
  rw [←inv]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg (chartMeridianVelocity f t f.point i • ·) (radius_material_column f r i).symm)

/-- One physical germ supplies both normalized differential identities at
its mark, with a common C² realization on a source neighborhood. -/
theorem local_physical_meridian_pushforwards {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0 < y 0) (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    ∃ (g : P → BasedFrame d) (u : P → V),g y=f ∧ MeridianChartAgreement f (fun q => (g q).state) u s t y ∧
      let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
      let G := dot s.spin s.spin
      ContDiffAt ℝ 2 Ξ y ∧ ∀ b,fderiv ℝ Ξ y (meridianInputField b y) =
        polynomialVelocity (if b=0 then normalizedRadialPoly d G else normalizedAxialPoly d (Real.sqrt G)) (Ξ y) := by
  obtain ⟨g,u,gy,matchChart,_⟩ := local_meridian_chart_family f s t y
  refine ⟨g,u,gy,matchChart,chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ matchChart) (gy ▸ push) ?_⟩
  have val : u y=chartMeridianVelocity f t f.point := by simpa only [Function.comp_apply,placed_meridian_slice_mark] using matchChart.2.self_of_nhds
  rw [gy,val]; exact chart_velocity_material_value f s t _ hy pos inj push

/-- A single radius-indexed family agreeing locally with its Cartesian chart
at every positive mark supplies the normalized regularity, both pushforwards,
the measured velocity and its Killing kernel equation. -/
theorem cylinder_from_meridian_chart_agreement (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (bound : DimensionBound d) (iso : IsolatedBrackets d) (circle : CircleGeometry)
    (circles : ∀ y : P, 0 < y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v = ‖brackets (dilation (y 0) (g y).state)‖) :
    let G := dot s.spin s.spin
    let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
    let K := closure (Ξ '' {y | 0 < y 0})
    MeridianAmbientFlow K (polynomialVelocity (normalizedRadialPoly d G)) →
    MeridianAmbientFlow K (polynomialVelocity (normalizedAxialPoly d (Real.sqrt G))) →
    ∃ z ∈ closure (rotationReading (fun q => (g q).state) u '' {y | 0 < y 0}),realizedAngularCylinder d s t k l z := by
  intro G Ξ K radial axial
  have vel (y : P) (hy : 0 < y 0) :
      s.field (g y).chart.base.coords = ∑ i,u y i • (radiusRulers (g y) (y 0) 0).2.2.1 i := by
    have val := (agree y hy).2.self_of_nhds
    simp only [Function.comp_apply,placed_meridian_slice_mark] at val
    rw [val]; exact chart_velocity_material_value _ s t _ hy pos inj (input y hy).1
  have jets (y : P) (hy : 0 < y 0) := chart_agreement_meridian_jets g u s t y hy pos inj
    (agree y hy) (input y hy).1 (vel y hy)
  exact cylinder_from_meridian_pushforwards d g u s t k l pos inj ns nt ps pt slope
    (fun y hy => ⟨(input y hy).1,vel y hy,(input y hy).2⟩)
    (fun y hy => physical_meridian_killing_kernel (g y) s t (u y) _ hy pos inj (input y hy).1 (vel y hy))
    bound iso circle circles (fun y hy => (jets y hy).1.contDiffWithinAt)
    (fun y hy => (jets y hy).2 0) (fun y hy => (jets y hy).2 1) radial axial

end
end Ericksen.Plane
