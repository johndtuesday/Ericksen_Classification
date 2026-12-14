import Ericksen.FactorialInteriorSeries
import Ericksen.VariableBranchClassification

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The interior PDE estimate sufficient for Lemma B.18. Starting with
a C³ placement, C² pressure, and the actual mixed equations near the mark,
one needs smoothness and uniform factorial derivative bounds on one ball. -/
def mixedFactorialInteriorEstimates : Prop :=
  ∀ (F : V→V) (P : V→ℝ) (x : V), ContDiffAt ℝ 3 F x → ContDiffAt ℝ 2 P x →
    (∀ᶠ y in 𝓝 x,mixedResidual (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0)) →
    ∃ r C A : ℝ, 0<r ∧ 0≤C ∧ 0<A ∧ ContDiffOn ℝ ∞ F (Metric.ball x r) ∧
      ∀ z∈Metric.ball x r, ∀ n : ℕ, ‖iteratedFDeriv ℝ n F z‖≤C*(n.factorial:ℝ)*A^n

/-- Interior derivative estimates for the mixed PDE imply the exact
interior analyticity obligation used in the physical return. -/
theorem mixed_regularity_of_factorial (h : mixedFactorialInteriorEstimates) : mixedInteriorRegularity := by
  intro F P x sf sp eq
  obtain ⟨_,_,_,hr,hc,ha,smooth,bound⟩ := h F P x sf sp eq
  exact analytic_of_interior_factorial hr hc ha smooth bound

/-- The variable branch at a possibly critical mark follows from the
specialized interior estimates and the physical equilibrium and variation
hypotheses. No analytic or spectral patch is supplied by the caller. -/
theorem variable_necessity_of_factorial (h : mixedFactorialInteriorEstimates) (c : Chart) (inc : incompressible c)
    (vary : ∀ r : ℝ,0<r → ∃ a∈Metric.ball (placed c c.base.coords) r,∃ b∈Metric.ball (placed c c.base.coords) r,
      tracePair (spatialB c a)≠tracePair (spatialB c b)) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f :=
  variable_necessity_of_interior (mixed_regularity_of_factorial h) c inc vary

end
end Ericksen.Variable
