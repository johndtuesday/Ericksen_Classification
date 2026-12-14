import PaperPolar
import AppendixJ.BalanceBound
import AppendixJ.BalanceMinors

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- The ordinary chart needs four quadratic and six binary profiles. -/
theorem paper_balance_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Balance.AllChecksE) :
    DimensionBound d :=
  paper_polar_dimension pos lo hi det (Balance.previous data)

theorem ordered_dimension_from_balance
    (polys : Balance.Determinants)
    (entries : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Balance.Comparisons s u)
    (data : Balance.AllChecksE) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_polar (fun s u hs lo hi =>
    Balance.identities hs lo hi polys (entries s u hs lo hi)) (Balance.previous data)

end Ericksen.AppendixJ.Integration
