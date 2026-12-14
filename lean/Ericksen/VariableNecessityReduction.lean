import Ericksen.SixConstitutiveGerms

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The upstream implication from the six original pressure tests on a
regular current ball to the spectral data used by the geometry of B.2--B.16.
The output is one point in that ball. No classification is included. -/
def sixTestSpectralExtraction : Prop :=
  ∀ (c:Chart) (z:V) (r:ℝ),regularSixTestBall c z r →
    ∃ (y:V) (hs:inverseCoord c y∈c.source),y∈Metric.ball z r ∧
      regularVariableSpectralPatch (c.rebase (inverseCoord c y) hs)

/-- The variable-invariant part of necessity on the original marked
physical germ, conditional only on the specialized Morrey implication and
six-test spectral extraction. Neither analyticity, a classical seed, a
regular marked invariant, nor a preselected spectral subpatch is an input. -/
theorem variable_necessity_of_six_test_extraction (interior:mixedInteriorRegularity)
    (extract:sixTestSpectralExtraction) (c:Chart) (inc:incompressible c)
    (vary:∀ s:ℝ,0<s → ∃ y∈Metric.ball (placed c c.base.coords) s,∃ w∈Metric.ball (placed c c.base.coords) s,
      tracePair (spatialB c y)≠tracePair (spatialB c w)) :
    ∃ f:Family,regularVariableFamily f ∧ listedFamily c f := by
  apply critical_variable_return inc interior
  intro R pr
  obtain ⟨z,r,ball,sub⟩:=select_regular_six_test_ball inc vary pr
  obtain ⟨y,hy,mem,patch⟩:=extract c z r ball
  exact ⟨_,hy,sub _ mem,patch⟩
end
end Ericksen.Variable
