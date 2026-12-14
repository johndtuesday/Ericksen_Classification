import Ericksen.CompactMeridianAxialWitness
import Ericksen.FixedSpectrumBracketIsolation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- Radius normalization puts every limit velocity on the source-spin sphere. -/
theorem coherent_limit_speed {d : V} {g : P → BasedFrame d} {u : P → V}
    {s t : Generator 0} {k l : ℝ} (input : RotationMeridianMeasurements g u s t k l) :
    ∀ p∈closure (rotationReading (fun q => (g q).state) u '' {y : P | 0<y 0}),
      squareSum p.2=dot s.spin s.spin := by
  apply closure_minimal _ (isClosed_eq (g:=fun _ => dot s.spin s.spin) ?_ continuous_const)
  · rintro _ ⟨y,hy,rfl⟩
    change 0<y 0 at hy
    change (∑ i,(u y i/y 0)^2)=_
    simp_rw [div_pow,←Finset.sum_div]
    change squareSum (u y)/(y 0)^2=_
    rw [(input y hy).2.1]; field_simp [hy.ne']
  · exact continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp continuous_snd).pow 2)

/-- Compactness and the compatible-state dimension bound suffice for a
coherent physical family. Its entire signed state is constant and every
specified Cartesian chart has a regular marked cylinder. -/
theorem compact_coherent_rotation_cylinders {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {g : P → BasedFrame d} {u : P → V} {s t : Generator 0} {k l : ℝ}
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0) (input : RotationMeridianMeasurements g u s t k l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (bound : DimensionBound d) (compact : IsCompact (meridianStateClosure (familyMeridian g u))) :
    ∃ o,∀ y : P,0<y 0 →
      realAugmentedPoint (rotationReading (fun q => (g q).state) u y)=o ∧ Nonempty (MarkedCylinder (g y).chart) := by
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let z := familyMeridian g u
  have mark (y : P) (hy : 0<y 0) := coherent_family_measured_mark pos inj input hy (agree y hy)
  have jets := coherent_family_meridian_equations pos inj input agree
  have rad (r : ℝ) (pr : 0<r) (i : ℝ) := (jets r i pr).1
  have ax (r : ℝ) (pr : 0<r) (i : ℝ) := (jets r i pr).2
  let b : P := ![1,0]
  have hb : 0<b 0 := one_pos
  have seed : z 0 1∈actualLocus d G H k l :=
    ⟨g b,s,t,1,one_pos,ns,nt,rfl,rfl,ps,pt,(input b hb).1,(mark b hb).2.2,
      (input b hb).2.2.1,(input b hb).2.2.2,(mark b hb).1⟩
  have cases := closure_dimension_from_state_bound d g u s t k l pos inj ns nt ps pt slope
    (fun y p => ⟨(input y p).1,(mark y p).2.1,(input y p).2⟩)
    (fun y p => physical_meridian_killing_kernel (g y) s t (u y) _ p pos inj (input y p).1 (mark y p).2.1) bound
  have flat : ∃ o,∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
    rcases cases with ⟨p,mem,cyl⟩ | dim
    · have inside : realAugmentedPoint p∈meridianStateClosure z := family_meridian_closure g u ▸ ⟨p,mem,rfl⟩
      exact ⟨_,compact_meridian_cylinder_rigidity pos inj slope one_pos z seed compact inside
        (angular_cylinder_is_witness pos inj ns nt (coherent_limit_speed input p mem) cyl) rad ax⟩
    · apply low_dimensional_meridian_rigidity pos inj slope one_pos z seed compact _ rad ax
      change ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure (familyMeridian g u))))≤2
      rw [family_meridian_closure,complex_image_real_augmented]; exact dim
  obtain ⟨o,flat⟩ := flat
  refine ⟨o,fun y hy => ?_⟩
  have rep : (![y 0,y 1] : P)=y := by ext i;fin_cases i <;> rfl
  have same := flat _ hy (y 1)
  simp only [z,familyMeridian,rep] at same
  exact ⟨same.1,cylinder_of_same_readings (g y) s t pos inj hy ns nt ps pt (input y hy).1
    (mark y hy).2.2 (by simpa only [(input y hy).2.2.1,(input y hy).2.2.2] using slope)
    ((mark y hy).1 ▸ same.2)⟩

/-- Sampled coherent circles imply compactness at a fixed positive simple
spectrum. With the compatible-state bound this gives the cylinder in each
input chart of the entire positive-radius family. -/
theorem sampled_coherent_rotation_cylinders {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {g : P → BasedFrame d} {u : P → V} {s t : Generator 0} {k l : ℝ}
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0) (input : RotationMeridianMeasurements g u s t k l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (bound : DimensionBound d) (circle : CircleGeometry)
    (circles : ∀ y : P,0<y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v=‖brackets (dilation (y 0) (g y).state)‖) :
    ∃ o,∀ y : P,0<y 0 →
      realAugmentedPoint (rotationReading (fun q => (g q).state) u y)=o ∧ Nonempty (MarkedCylinder (g y).chart) := by
  have spec : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  exact compact_coherent_rotation_cylinders pos inj ns nt ps pt slope input agree bound
    (coherent_family_compact_speed pos inj input agree (fixed_spectrum_isolated_brackets d spec) circle circles).1

end
end Ericksen.Plane.CylinderModes
