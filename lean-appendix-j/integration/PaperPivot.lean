import PaperPolynomial
import AppendixJ.PivotBound

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- On the ordinary fixed section, only coefficient comparisons remain. -/
theorem paper_pivot_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Pivot.AllChecks) :
    DimensionBound d :=
  paper_polynomial_dimension pos lo hi det (Pivot.polynomial_tests data)

theorem ordered_dimension_from_pivots
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (data : Pivot.AllChecks) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_polynomials det (Pivot.polynomial_tests data)

end Ericksen.AppendixJ.Integration
