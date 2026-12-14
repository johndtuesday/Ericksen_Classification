import Ericksen.CylinderPressureCovector
import Ericksen.CylinderShearSpectrum
import Ericksen.CompactMeridianCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- A realized marked cylinder preserves the specified slope pair and
selects an actual axial principal value. The conclusion holds for a
matched Killing pair independently of how its axes are presented. -/
theorem realized_cylinder_slope_relation {d : V} {s t : Generator 0} {k l : ℝ} {z : Vec 17 × V}
    (realized : realizedAngularCylinder d s t k l z) : ∃ j, l = -(d j*k) := by
  obtain ⟨f,a,b,_,_,_,_,_,_,_,_,_,_,push,plus,minus,⟨m⟩⟩ := realized
  obtain ⟨j,hj⟩ := marked_cylinder_axial_stretch f m
  exact ⟨j,by rw [hj,←plus,←minus]; exact marked_cylinder_slope_identity m f.inc.1 a b push⟩

/-- Nonzero slopes select a unique principal squared stretch for
a simple spectrum. Positivity makes the two signs opposite. -/
theorem realized_cylinder_signed_spectrum {d : V} {s t : Generator 0} {k l : ℝ} {z : Vec 17 × V}
    (pos : ∀ j, 0 < d j) (inj : Function.Injective d) (slope : k ≠ 0 ∨ l ≠ 0)
    (realized : realizedAngularCylinder d s t k l z) :
    k ≠ 0 ∧ k*l < 0 ∧ ∃! j, -l/k = d j := by
  obtain ⟨j,h⟩ := realized_cylinder_slope_relation realized
  have hk : k ≠ 0 := by rintro rfl; simp_all
  have hr : -l/k = d j := by rw [h,neg_neg,mul_div_cancel_right₀ _ hk]
  refine ⟨hk,?_,j,hr,fun i hi => inj (hi.symm.trans hr)⟩
  rw [h]
  nlinarith only [mul_pos (pos j) (sq_pos_of_ne_zero hk)]

/-- For the complete calibrated family, one closure point carries
both the realized cylinder and the unique spectral slope ratio. -/
theorem compact_meridian_family_resonance (d : V) (g : P → BasedFrame d) (u : P → V)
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
    ∃ z ∈ closure (rotationReading (fun q => (g q).state) u '' {y | 0 < y 0}),
      realizedAngularCylinder d s t k l z ∧ k ≠ 0 ∧ k*l < 0 ∧ ∃! j, -l/k = d j := by
  obtain ⟨z,hz,realized⟩ := cylinder_from_compact_meridian_family d g u s t k l pos inj ns nt ps pt
    slope input agree bound iso circle circles
  exact ⟨z,hz,realized,realized_cylinder_signed_spectrum pos inj slope realized⟩

end
end Ericksen.Plane
