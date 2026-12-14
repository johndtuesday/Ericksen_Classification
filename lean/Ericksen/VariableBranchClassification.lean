import Ericksen.PhysicalSpectralExtraction
import Ericksen.SixConstitutiveCriterion

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Corollary B.19 on a connected analytic material region. Two distinct
physical readings anywhere in that region suffice, even at a critical
mark. The assumed equilibria are precisely the six original trial germs. -/
theorem six_tests_connected_variable_classification {c : Chart} (iso : isochoric c)
    (tests : ∀ i : Fin 6,∃ p : V→ℝ,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords))
    {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) (base : c.base.coords∈U) (sub : U⊆c.source)
    (an : AnalyticOnNhd ℝ (placed c) U) {a b : V} (ha : a∈U) (hb : b∈U)
    (diff : tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f :=
  connected_analytic_variable_return ((incompressible_iff_six_trial_pressures c).mpr ⟨iso,tests⟩)
    six_test_spectral_extraction op conn base sub an ha hb diff

/-- The marked variable-invariant necessity theorem given only the
specialized external interior-analyticity implication from B.18. There is
no remaining spectral-extraction or axis-continuation assumption. -/
theorem variable_necessity_of_interior (interior : mixedInteriorRegularity) (c : Chart) (inc : incompressible c)
    (vary : ∀ r : ℝ,0<r → ∃ a∈Metric.ball (placed c c.base.coords) r,∃ b∈Metric.ball (placed c c.base.coords) r,
      tracePair (spatialB c a)≠tracePair (spatialB c b)) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f :=
  variable_necessity_of_six_test_extraction interior six_test_spectral_extraction c inc vary

/-- Apply the external B.18 implication pointwise on a connected material
region. Neo-Hookean pressure germs along the region may differ. The other
five trials are needed only at the original marked point. -/
theorem connected_variable_classification_of_interior (interior : mixedInteriorRegularity) {c : Chart}
    (iso : isochoric c) (tests : ∀ i : Fin 6,∃ p : V→ℝ,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords))
    {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) (base : c.base.coords∈U) (sub : U⊆c.source)
    (localNeo : ∀ x (hx : x∈U),isochoric (c.rebase x (sub hx)) ∧
      ∃ p : V→ℝ,pressureBalances (spatialB c) p (placed c x)) {a b : V} (ha : a∈U) (hb : b∈U)
    (diff : tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f := by
  apply six_tests_connected_variable_classification iso tests op conn base sub _ ha hb diff
  intro x hx
  obtain ⟨ix,p,bp⟩:=localNeo x hx
  exact (physical_analytic_return interior (c.rebase x (sub hx)) p ix bp).1

end
end Ericksen.Variable
