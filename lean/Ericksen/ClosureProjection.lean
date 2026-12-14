import Ericksen.ProjectionDimension

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian

/-- For the positive-radius family of physical matched pure rotations
with a nonzero longitudinal pressure slope, the normalized closure contains
a realized marked cylinder or has complex Zariski dimension at most two.
The source bound is the original compatible-state transcendence-degree bound. -/
theorem closure_dimension_from_state_bound (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (kernel : ∀ y : P,0<y 0 → let z:=rotationReading (fun q=>(g q).state) u y
      motionColumns d z.1 (Fin.snoc z.2 0)=0)
    (bound : DimensionBound d) :
    let K:=closure (rotationReading (fun y=>(g y).state) u '' {y | 0<y 0})
    (∃ z∈K,realizedAngularCylinder d s t k l z) ∨
      ringKrullDim (AugmentedRing ⧸ vanishingIdeal (augmentedPoint '' K))≤2 := by
  have nz : dot s.spin s.spin≠0 := fun h=>ns (dotProduct_self_eq_zero.mp h)
  exact closure_cylinder_or_dimension_two d g u s t k l pos inj ns nt ps pt slope input kernel
    (rank_two_projection_dimension d _ (Complex.ofReal_ne_zero.mpr nz) bound)

end
end Ericksen.Plane
