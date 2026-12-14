import PaperNormal
import AppendixJ.QuadBound

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- The ordinary chart needs three further quadratic comparisons and the cubic. -/
theorem paper_quadratic_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Quadratic.AllChecksQ) :
    DimensionBound d :=
  paper_normal_dimension pos lo hi det (Quadratic.previous data)

theorem ordered_dimension_from_quadratics
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (data : Quadratic.AllChecksQ) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_normal_rows det (Quadratic.previous data)

end Ericksen.AppendixJ.Integration
