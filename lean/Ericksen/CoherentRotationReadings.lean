import Ericksen.RealizedCylinderReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The measured inputs of the compact meridian family theorem. The same two
Cartesian motions and force slopes occur at every positive-radius mark. -/
def RotationMeridianMeasurements {d : V} (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) : Prop :=
  ∀ y : P,0<y 0 → let f:=g y
    forwardMatch f s t ∧ squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
    forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l

/-- The twenty normalized readings on the positive-radius meridian, with
axial label first and radius second as in the one-limit theorem. -/
def familyMeridian {d : V} (g : P → BasedFrame d) (u : P → V) (i r : ℝ) :=
  realAugmentedPoint (rotationReading (fun q => (g q).state) u ![r,i])

/-- The normalized family reading at each positive-radius base is its own
physical mark. The measured velocity norm gives the actual distance to the axis. -/
theorem coherent_family_measured_mark {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {g : P → BasedFrame d} {u : P → V} {s t : Generator 0} {k l : ℝ}
    (input : RotationMeridianMeasurements g u s t k l)
    {y : P} (hy : 0<y 0) (agree : MeridianChartAgreement (g y) (fun q => (g q).state) u s t y) :
    let f := g y
    let p := rotationReading (fun q => (g q).state) u y
    realAugmentedPoint p=normMark f t (y 0) ∧
      s.field f.chart.base.coords=∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i ∧
      speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin := by
  intro f p
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark,f] using agree.2.self_of_nhds
  have expansion := chart_velocity_material_value f s t _ hy pos inj (input y hy).1
  rw [←val] at expansion
  refine ⟨?_,expansion,?_⟩
  · dsimp [p,realAugmentedPoint,rotationReading,normMark,f] at *; rw [val]
  · exact (measured_ruler_readback _ (radius_ruler_mark f hy pos inj).2.1.2.2.1 _ _ expansion).2.trans (input y hy).2.1

/-- Local Cartesian chart agreement at every mark gives both original meridian
ODEs everywhere, with the correct inverse radius in each direction. -/
theorem coherent_family_meridian_equations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {g : P → BasedFrame d} {u : P → V} {s t : Generator 0} {k l : ℝ}
    (input : RotationMeridianMeasurements g u s t k l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (r i : ℝ) (hr : 0<r) :
    let G := dot s.spin s.spin
    let z := familyMeridian g u
    HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r ∧
      HasDerivAt (fun j => z j r) (r⁻¹ • stateField d G 1 (z i r)) i := by
  let y : P := ![r,i]
  have jets := chart_agreement_meridian_jets g u s t y hr pos inj (agree y hr) (input y hr).1
    (coherent_family_measured_mark pos inj input hr (agree y hr)).2.1
  exact meridian_slice_derivatives _ _ hr.ne' (jets.1.differentiableAt (by decide)) jets.2

/-- The two conventions for the compact closure agree exactly, including the
three normalized velocity entries and all signed state coordinates. -/
theorem family_meridian_closure {d : V} (g : P → BasedFrame d) (u : P → V) :
    meridianStateClosure (familyMeridian g u)=realAugmentedPoint ''
      closure (rotationReading (fun q => (g q).state) u '' {y : P | 0<y 0}) := by
  rw [real_augmented_image_closure,image_image]
  apply congrArg closure
  ext x
  constructor
  · rintro ⟨i,r,pr,rfl⟩; exact ⟨![r,i],pr,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have rep : (![y 0,y 1] : P)=y := by ext j; fin_cases j <;> rfl
    exact ⟨y 1,y 0,hy,by simp only [familyMeridian,rep,Function.comp_apply]⟩

/-- The physical circle bounds and isolated brackets supply compactness for
the signed family and preserve the unit-radius squared speed at every limit. -/
theorem coherent_family_compact_speed {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {g : P → BasedFrame d} {u : P → V} {s t : Generator 0} {k l : ℝ}
    (input : RotationMeridianMeasurements g u s t k l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (iso : IsolatedBrackets d) (circle : CircleGeometry)
    (circles : ∀ y : P,0<y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v=‖brackets (dilation (y 0) (g y).state)‖) :
    IsCompact (meridianStateClosure (familyMeridian g u)) ∧
      ∀ z∈closure (rotationReading (fun q => (g q).state) u '' {y : P | 0<y 0}),
        squareSum z.2=dot s.spin s.spin := by
  let G := dot s.spin s.spin
  have root : (Real.sqrt G)^2=G := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
  obtain ⟨compact,level⟩ := compact_normalized_rotation_image d circle (Real.sqrt G) (fun q => (g q).state) u iso pos inj (by
    intro y hy
    obtain ⟨U,b,_,_,sys⟩ := (g y).system pos inj
    have vel := (coherent_family_measured_mark pos inj input hy (agree y hy)).2.1
    refine ⟨sys.state_mem_scaled b,?_,physical_meridian_killing_kernel (g y) s t (u y) _ hy pos inj (input y hy).1 vel,circles y hy⟩
    rw [root]
    change (∑ i,(u y i/y 0)^2)=G
    simp_rw [div_pow,←Finset.sum_div]
    change squareSum (u y)/(y 0)^2=G
    rw [(input y hy).2.1]; field_simp [hy.ne',G])
  have cont : Continuous realAugmentedPoint := continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  exact ⟨family_meridian_closure g u ▸ compact.image cont,fun _ h => (level h).2.1.trans root⟩

end
end Ericksen.Plane.CylinderModes
