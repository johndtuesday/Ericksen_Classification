import Ericksen.MixedPhysicalExclusion
import Ericksen.FullyTwistingSimilarityLine
import Ericksen.PureDilationRotationExclusion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility CylinderModes

/-- Every matched unit-rate pair at an actual fully twisting mark has
nonzero material and spatial spins, under the dimension bound for its spectrum. -/
theorem fully_twisting_both_spins {d} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) (twist : ∀ i,principalTwist f.axes i f.point≠0)
    (Y D : Generator 1)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    Y.spin≠0 ∧ D.spin≠0 := by
  have mixed : ¬((Y.spin≠0 ∧ D.spin=0) ∨ (Y.spin=0 ∧ D.spin≠0)) := fun h=>
    twist 0 ((physical_mixed_exclusion f pos inj bound Y D h push).2.self_of_nhds 0)
  by_cases sy : Y.spin=0
  · by_cases sd : D.spin=0
    · obtain ⟨i,zero⟩:=matched_pure_dilation_exclusion f pos inj bound one_ne_zero Y D sy sd push
      exact (twist i zero).elim
    · exact (mixed (Or.inr ⟨sy,sd⟩)).elim
  · exact ⟨sy,fun h=>mixed (Or.inl ⟨sy,h⟩)⟩

/-- Full twisting gives a matched pair with both rotations present on the
original real germ. Every matched pair of rate one has the same two spins
and translations as this pair. -/
theorem fully_twisting_unique_rotating_pair {d} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ Y D : Generator 1,Y.spin≠0 ∧ D.spin≠0 ∧
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) ∧
      ∀ P Q : Generator 1,(∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (P.field y)=Q.field (placed f.chart y)) →
        P.spin=Y.spin ∧ P.translation=Y.translation ∧ Q.spin=D.spin ∧ Q.translation=D.translation := by
  obtain ⟨Y,D,law,unique⟩:=fully_twisting_unique_rate_one f pos inj bound twist
  obtain ⟨left,right⟩:=fully_twisting_both_spins f pos inj bound twist Y D law
  exact ⟨Y,D,left,right,law,unique⟩

end
end Ericksen.Plane.Dilation
