import Ericksen.PhysicalStrainThirdJet

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Cartesian components of the two principal meridian coordinate directions in
the based cylindrical ruler ordered radial, angular, axial. -/
def meridianAxis (b : Fin 2) : Fin 3 := if b=0 then 0 else 2

/-- Along the actual meridian all three unit directions keep the same Cartesian
values. Purity of the source rotation is used for the angular director. -/
theorem constant_meridian_ruler {d : V} (f g : BasedFrame d) (s : Generator 0) (y q : P)
    (hy : y 0≠0) (hq : q 0≠0) (spin : dot s.spin s.spin≠0) (pure : dot s.spin s.translation=0)
    (mark : g.chart.base.coords=sourceMeridianSlice f s y q)
    (sign : signedRulerVolume (radiusRulers g (q 0) 0).2.2.1=signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) :
    physicalDirections g s (q 0)=physicalDirections f s (y 0) := by
  funext a; fin_cases a
  · change sourceMeridianDirection s g.chart.base.coords (q 0) (signedRulerVolume (radiusRulers g (q 0) 0).2.2.1) 0=sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) 0
    rw [mark,sign,directions_at_slice f s y q hy hq spin]
  · change (Real.sqrt _)⁻¹ • (q 0)⁻¹ • s.field g.chart.base.coords=(Real.sqrt _)⁻¹ • (y 0)⁻¹ • s.field f.chart.base.coords
    rw [mark,slice_pure_velocity f s y q hy spin pure,smul_smul (q 0)⁻¹]
    congr 2; field_simp
  · change sourceMeridianDirection s g.chart.base.coords (q 0) (signedRulerVolume (radiusRulers g (q 0) 0).2.2.1) 1=sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) 1
    rw [mark,sign,directions_at_slice f s y q hy hq spin]

/-- Material tensor entries of the original placement in a single fixed basis
at a variable source point. -/
def sourceGram {d : V} (f : BasedFrame d) (D : Mat) (x : V) (a b : Fin 3) :=
  dotProduct (fderiv ℝ (placed f.chart) x (D a)) (fderiv ℝ (placed f.chart) x (D b))

/-- From one matched germ choose an actual normalized meridian family whose
tensor observations agree locally with the original placement in its fixed ruler. -/
theorem fixed_meridian_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0)
    (pure : dot s.spin s.translation=0) (push : forwardMatch f s t) :
    let G := dot s.spin s.spin
    let D := physicalDirections f s (y 0)
    ∃ Ξ : P → AugmentedIndex → ℝ,Ξ y=normMark f t (y 0) ∧ DifferentiableAt ℝ Ξ y ∧
      (∀ b,fderiv ℝ Ξ y (meridianInputField b y)=stateField d G b (Ξ y)) ∧
      ∀ᶠ q in 𝓝 y,∀ i j,stateStrain d G i j (Ξ q)=sourceGram f D (sourceMeridianSlice f s y q) i j := by
  intro G D
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  let H := placedMeridianSlice f s y
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark] using agreement.2.self_of_nhds
  have vel := chart_velocity_material_value f s t (y 0) hy pos inj push
  have jets := chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ agreement) (gy ▸ push)
    (by rw [gy,val]; exact vel)
  refine ⟨Ξ,?_,jets.1.differentiableAt (by decide),jets.2,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [positive,reb,orientation_of_rebases f g s y hy pos inj reb,agreement.2,
    src.eventually (eventually_eventually_nhds.mpr push)] with q hq rb orient uv mov
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=H q := by unfold BasedFrame.point; rw [chart]; rfl
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point]; simpa [Function.comp_apply,chartMeridianVelocity,axes,H] using uv
  have xi : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  have pushq : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact mov
  have dir := constant_meridian_ruler f (g q) s y q hy.ne' hq.ne' (fun h => ss (dotProduct_self_eq_zero.mp h)) pure mark orient
  intro i j
  rw [xi,physical_strain_reading _ _ _ hq pos inj pushq,dir,mark,chart]
  rfl

end
end Ericksen.Plane.CylinderModes
