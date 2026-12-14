import Ericksen.PhysicalConstantSpectrum
import Ericksen.PhysicalVariableGermReturn
import Ericksen.RepeatedSpectrumEquivalence

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Variation refers to the two actual spatial readings on every ball
around the original current mark, even when their differentials vanish
at the mark. -/
def tracePairVariesAt (c : Chart) : Prop :=
  ∀ r : ℝ,0<r → ∃ a∈Metric.ball (placed c c.base.coords) r,∃ b∈Metric.ball (placed c c.base.coords) r,
    tracePair (spatialB c a)≠tracePair (spatialB c b)

/-- Only a simple ordered unit-product spectrum realized throughout a
neighborhood of this physical mark requires a complex dimension estimate.
Pointwise diagonalizations on that neighborhood need no regularity. -/
def markedFixedDimension (c : Chart) : Prop :=
  ∀ d : V,(∀ i,0<d i) → d 2<d 1 → d 1<d 0 → (∏ i,d i)=1 →
    (∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal d)) → DimensionBound d

/-- With an analytic placement at this material mark, varying invariant
readings give a listed family without an external regularity theorem or
any dimension estimate. The regular subpatch may miss the original mark. -/
theorem variable_return_of_marked_analytic {c : Chart} (inc : incompressible c)
    (an : AnalyticAt ℝ (placed c) c.base.coords) (vary : tracePairVariesAt c) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f := by
  obtain ⟨N,op,atN,sub,vol⟩:=inc.1
  obtain ⟨R,pr,B⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds atN) an.eventually_analyticAt)
  obtain ⟨z,r,regular,back⟩:=select_regular_six_test_ball inc vary pr
  obtain ⟨y,hy,mem,patch⟩:=six_test_spectral_extraction c z r regular
  exact variable_subpatch_based_classification pr (fun y h=>sub (B h).1) (fun y h=>(B h).2)
    (fun y h=>vol y (B h).1) (back y mem) patch

/-- A repeated principal reading is needed only at the mark when the two
invariants are locally constant. Positivity and the full neighboring
orthogonal orbit follow from the actual placement. There is no external
analyticity or dimension input in this branch, including triple stretch. -/
theorem repeated_mark_geometric_return {c : Chart} (inc : incompressible c)
    (fixed : ∀ᶠ y in 𝓝 (placed c c.base.coords),tracePair (spatialB c y)=tracePair (spatialB c (placed c c.base.coords)))
    {m s : ℝ} {Q : Mat} (o : Q.transpose*Q=1)
    (h : BlockStress.conjugate Q (spatialB c (placed c c.base.coords))=diagonal ![m,m,s]) :
    Ericksen.Repeated.doubleListed c := by
  have pos:=(marked_principal_values inc.1 o h).1
  exact (Ericksen.Repeated.repeated_spectrum_equivalence c (pos 0) (pos 2)
    (physical_fixed_spectrum_of_trace_pair inc.1 o h fixed)).mp inc

end
end Ericksen.Variable
