import PaperPivot
import AppendixJ.NormalBound

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- Use the verified first derivatives and the graph of the seven equations. -/
theorem paper_normal_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Normal.AllTests) :
    DimensionBound d :=
  paper_pivot_dimension pos lo hi det (Normal.previous data)

theorem ordered_dimension_from_normal_rows
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (data : Normal.AllTests) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_pivots det (Normal.previous data)

end Ericksen.AppendixJ.Integration
