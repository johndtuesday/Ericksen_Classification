import Ericksen.MeridianJetCylinder
import Ericksen.CompactMeridianFlow

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- All derivatives of an augmented polynomial velocity exist globally. -/
theorem polynomial_velocity_smooth_all (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ) :
    ContDiff ℝ ∞ (polynomialVelocity A) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun y => MvPolynomial.eval y (A i))
  induction A i using MvPolynomial.induction_on with
  | C v => simpa using (contDiff_const (c := v) : ContDiff ℝ ∞ (fun _ : AugmentedIndex → ℝ => v))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply (𝕜 := ℝ) (E := ℝ) i)

/-- A coherent family on the positive half-plane gives a realized cylinder
in the compact closure. The two ambient flow germs are constructed. -/
theorem cylinder_from_compact_meridian_family (d : V) (g : P → BasedFrame d) (u : P → V)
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
      realizedAngularCylinder d s t k l z := by
  let G := dot s.spin s.spin
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  have vel (y : P) (hy : 0 < y 0) :
      s.field (g y).chart.base.coords = ∑ i,u y i • (radiusRulers (g y) (y 0) 0).2.2.1 i := by
    have val := (agree y hy).2.self_of_nhds
    simp only [Function.comp_apply,placed_meridian_slice_mark] at val
    rw [val]; exact chart_velocity_material_value _ s t _ hy pos inj (input y hy).1
  have jets (y : P) (hy : 0 < y 0) := chart_agreement_meridian_jets g u s t y hy pos inj
    (agree y hy) (input y hy).1 (vel y hy)
  have root : (Real.sqrt G)^2 = G := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
  obtain ⟨compact,_⟩ := compact_normalized_rotation_image d circle (Real.sqrt G) (fun y => (g y).state) u iso pos inj (by
    intro y hy
    obtain ⟨U,b,_,_,sys⟩ := (g y).system pos inj
    refine ⟨sys.state_mem_scaled b,?_,physical_meridian_killing_kernel (g y) s t (u y) _ hy pos inj (input y hy).1 (vel y hy),circles y hy⟩
    rw [root]
    change (∑ i,(u y i/y 0)^2) = G
    simp_rw [div_pow,←Finset.sum_div]
    change squareSum (u y)/(y 0)^2 = G
    rw [(input y hy).2.1]; field_simp [hy.ne',G])
  have ct : Continuous realAugmentedPoint := continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  have packed : IsCompact (closure (Ξ '' {y | 0 < y 0})) := by
    have h := compact.image ct
    rwa [real_augmented_image_closure,image_image] at h
  have sm : DifferentiableOn ℝ Ξ {y | 0 < y 0} := fun y hy =>
    ((jets y hy).1.differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨R⟩ := compact_meridian_ambient_flow Ξ _ 0 packed
    (polynomial_velocity_smooth_all (normalizedRadialPoly d G)) sm (fun y hy => (jets y hy).2 0)
  obtain ⟨Z⟩ := compact_meridian_ambient_flow Ξ _ 1 packed
    (polynomial_velocity_smooth_all (normalizedAxialPoly d (Real.sqrt G))) sm (fun y hy => (jets y hy).2 1)
  exact cylinder_from_meridian_chart_agreement d g u s t k l pos inj ns nt ps pt slope input agree
    bound iso circle circles R Z

end
end Ericksen.Plane
