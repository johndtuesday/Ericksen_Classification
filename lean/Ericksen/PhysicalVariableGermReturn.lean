import Ericksen.ProperEllipticInterior
import Ericksen.FiniteVariableClassification

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The physical Appendix B theorem at the marked point. Six independent
pressure germs, C³ regularity of the placement, unit volume, and variation
in every spatial neighborhood suffice. The initial inverse is only the
given local homeomorphism inverse. The sole external parameter is the
analytic interior theorem for general first-jet constraints. -/
theorem physical_variable_germ_return (morrey : analyticConstraintInterior)
    (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (six : finiteSixPressures e x)
    (vary : ∀ r : ℝ,0<r → ∃ a∈Metric.ball (e x) r,∃ b∈Metric.ball (e x) r,
      tracePair (finiteSpatialStrain e a)≠tracePair (finiteSpatialStrain e b)) :
    ∃ (c : Chart) (f : Family),c.base.coords=x ∧ placed c=(e : V→V) ∧
      inverseCoord c=(e.symm : V→V) ∧ regularVariableFamily f ∧ listedFamily c f := by
  have interior:=mixed_of_analytic_constraint_interior morrey
  obtain ⟨p,bal⟩:=finite_first_pressure hx sf six
  obtain ⟨c,b,F,G,iso⟩:=finite_chart_from_pressure interior e hx sf six.1 bal
  obtain ⟨B,E⟩:=chart_strain_transfer F G
  have tests (i : Fin 6) : ∃ p,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords) := by
    rw [E,F,b];exact six.2 i
  have inc := (incompressible_iff_six_trial_pressures c).mpr ⟨iso,tests⟩
  obtain ⟨f,h⟩:=variable_necessity_of_interior interior c inc (by rwa [B,F,b])
  exact ⟨c,f,b,F,G,h⟩

/-- B.19 on a prescribed connected material region with remote variation.
Universal equilibrium is local at each material point. The external
principle is specialized inside the proof to the determinant constraint. -/
theorem physical_connected_variable_return (morrey : analyticConstraintInterior)
    (e : PartialHomeomorph V V) {x a b : V} {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (hx : x∈U) (sub : U⊆e.source) (sf : ContDiffOn ℝ 3 (e : V→V) U)
    (univ : ∀ z∈U,finiteUniversal e z) (ha : a∈U) (hb : b∈U)
    (diff : tracePair (finiteSpatialStrain e (e a))≠tracePair (finiteSpatialStrain e (e b))) :
    ∃ (c : Chart) (f : Family),c.base.coords=x ∧ c.source=U ∧ c.target=e '' U ∧
      placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ regularVariableFamily f ∧ listedFamily c f :=
  finite_universal_variable_classification (mixed_of_analytic_constraint_interior morrey) e op conn hx sub sf univ ha hb diff

end
end Ericksen.Variable
